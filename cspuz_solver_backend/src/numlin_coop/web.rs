//! Single-threaded message driver. Worker zero also owns the partition and
//! pool. Only the coordinator can commit answers, close leaves or accept a split.
use super::pool::{Batch, Clause};
use super::split::Path;
use super::*;
use crate::cubes::Problem;
use crate::numlin_web::answer_json;
use json::{object, JsonValue as Value};
use std::sync::Arc;

type Reply = Result<Value, String>;

// Literal numbers are valid only after the fingerprint handshake. Look them
// up in the local model instead of constructing unchecked Glucose literals.
struct Wire {
    vars: Vec<Lit>,
    width: usize,
    height: usize,
}

fn encode(p: Lit) -> usize {
    2 * p.var().index() + usize::from(p.is_negated())
}

fn encode_answer(answer: &Answer) -> String {
    answer
        .horizontal
        .iter()
        .chain(&answer.vertical)
        .flatten()
        .map(|&v| if v { '1' } else { '0' })
        .collect()
}

fn encode_clauses(batch: &Batch) -> Vec<Vec<usize>> {
    batch
        .clauses
        .iter()
        .map(|c| match &**c {
            Clause::Local(Flow::On, lits) => lits.iter().copied().map(encode).collect(),
            // With no edge map, only the empty clause is portable.
            Clause::Edges(edges) if edges.is_empty() => vec![],
            _ => unreachable!(),
        })
        .collect()
}

impl Wire {
    fn lit(&self, value: &Value) -> Result<Lit, String> {
        let n = value.as_usize().ok_or("invalid literal")?;
        let &p = self.vars.get(n / 2).ok_or("unknown SAT variable")?;
        Ok(if n % 2 == 0 { p } else { !p })
    }

    fn path(&self, v: &Value) -> Result<Path, String> {
        if !v.is_array() {
            return Err("expected literal array".into());
        }
        v.members().map(|p| self.lit(p)).collect()
    }

    fn answer(&self, v: &Value) -> Result<Answer, String> {
        let (w, h) = (self.width, self.height);
        let bits = v.as_str().ok_or("missing answer")?.as_bytes();
        if bits.len() != (w - 1) * h + (h - 1) * w || !bits.iter().all(|b| matches!(b, b'0' | b'1'))
        {
            return Err("invalid answer projection".into());
        }
        let mut bits = bits.iter().map(|&b| b == b'1');
        let mut grid = |h: usize, w| (0..h).map(|_| bits.by_ref().take(w).collect()).collect();
        Ok(Answer {
            horizontal: grid(h, w - 1),
            vertical: grid(h - 1, w),
        })
    }

    fn batch(&self, v: &Value) -> Result<Batch, String> {
        if !v["clauses"].is_array() || !v["blockers"].is_array() {
            return Err("missing exchange batch".into());
        }
        let mut batch = Batch::default();
        for a in v["blockers"].members() {
            batch.answers.push(self.answer(a)?);
        }
        for c in v["clauses"].members() {
            batch
                .clauses
                .push(Arc::new(Clause::Local(Flow::On, self.path(c)?)));
        }
        Ok(batch)
    }
}

struct Session {
    solver: NumlinSearch,
    candidates: Candidates,
    exchange: Exchange,
    interval: u64,
    wire: Wire,
    coordinator: Option<Coordinator>,
}

impl Session {
    fn new(url: &str, v: &Value) -> Result<Self, String> {
        let p = Problem::from_url(url, 0)?;
        let clues: Vec<Vec<_>> = (0..p.height())
            .map(|y| (0..p.width()).map(|x| p[(y, x)]).collect())
            .collect();
        let id = v["id"].as_usize().ok_or("missing worker id")?;
        let opts = Options {
            mode: Mode::Adaptive,
            threads: v["threads"].as_usize().ok_or("missing worker count")?,
            max: v["max"].as_usize().unwrap_or(2),
            cubes: v["cubes"].as_usize().unwrap_or(0),
            split_warmup: v["split_warmup"].as_u64(),
            split_after: v["split_after"].as_u64().unwrap_or(0),
            check: v["check"].as_bool().unwrap_or(false),
            ..Options::default()
        };
        let interval = v["interval"].as_u64().unwrap_or(opts.interval);
        if id >= opts.threads
            || opts.threads > 64
            || opts.max == 0
            || opts.max > 2
            || opts.cubes > 32768
            || !(1..=1_000_000).contains(&interval)
        {
            return Err("invalid cooperative search options".into());
        }
        let model = NumlinOptions {
            flow: Flow::On,
            ..opts.model
        };
        let previous = Config::default();
        configure_seed(id);
        let mut solver = NumlinSearch::new(&clues, model);
        Config::set_default(previous);
        solver.set_export_limits(opts.size, opts.lbd);
        let wire = Wire {
            width: p.width(),
            height: p.height(),
            vars: solver.positive_literals(),
        };
        let exchange = Exchange::new(id, Flow::On, Share::All, false, &solver, None);
        let candidates = Candidates::new(&solver, opts.split, opts.probes);
        let coordinator = (id == 0).then(|| Coordinator::new(opts, &mut solver, &candidates));
        Ok(Self {
            solver,
            candidates,
            exchange,
            interval,
            wire,
            coordinator,
        })
    }

    fn step(&mut self, v: &Value) -> Reply {
        let path = self.wire.path(&v["path"])?;
        // A clause can depend on *any* preceding blocker in this snapshot.
        self.exchange.install(&mut self.solver, self.wire.batch(v)?);
        let proposal = if v["probe"] == true {
            self.candidates.pick(&mut self.solver, &path)
        } else {
            None
        };
        let mut report = if let Some((lit, kind)) = proposal {
            // Do not assume the proposed literal until the coordinator commits
            // both halves. Another worker may have filled the queue meanwhile.
            object! {outcome:"split", literal:encode(lit), height:kind == Split::Height}
        } else {
            match self.solver.step(&path, self.interval) {
                Some(Some(answer)) => object! {outcome:"model", model:encode_answer(&answer)},
                Some(None) => object! {outcome:"closed"},
                None => object! {outcome:"yield"},
            }
        };
        let batch = self.exchange.export(&mut self.solver, None);
        report["clauses"] = encode_clauses(&batch).into();
        report["blockers"] = Value::new_array();
        report["conflicts"] = self.solver.conflicts().into();
        report["imports"] = self.exchange.imports.into();
        Ok(report)
    }

    fn handle(&mut self, v: &Value) -> Reply {
        if v["op"] == "step" {
            return self.step(v);
        }
        let team = self.coordinator.as_mut().ok_or("not the coordinator")?;
        if v["op"] == "start" {
            let hash = format!("{:016x}", self.solver.encoding_fingerprint());
            if !v["hashes"].is_array()
                || v["hashes"].len() != team.workers.len()
                || v["hashes"].members().any(|h| h.as_str() != Some(&hash))
            {
                return Err("different SAT encodings".into());
            }
        } else if v["op"] == "sync" {
            team.receive(&self.wire, v)?;
        } else {
            return Err("unknown cooperative operation".into());
        }
        team.dispatch(&self.wire)
    }
}

struct Worker {
    exchange: Exchange,
    path: Option<Path>,
    busy: bool,
    cube: usize,
    conflicts: u64,
    start: u64,
    last_split: u64,
}

struct Coordinator {
    opts: Options,
    pool: Pool,
    work: Partition,
    workers: Vec<Worker>,
    next_cube: usize,
    initial: usize,
    sent_answers: usize,
}

impl Coordinator {
    fn new(opts: Options, solver: &mut NumlinSearch, candidates: &Candidates) -> Self {
        let mut work = Partition::new(opts.check);
        work.start(solver, candidates, opts.initial_cubes(opts.threads));
        let initial = work.pending;
        let workers = (0..opts.threads)
            .map(|id| Worker {
                exchange: Exchange::new(id, Flow::On, Share::All, false, solver, None),
                path: None,
                busy: false,
                cube: 0,
                conflicts: 0,
                start: 0,
                last_split: 0,
            })
            .collect();
        Self {
            opts,
            pool: Pool::default(),
            work,
            workers,
            next_cube: 0,
            initial,
            sent_answers: 0,
        }
    }

    fn receive(&mut self, wire: &Wire, v: &Value) -> Result<(), String> {
        let id = v["id"].as_usize().ok_or("missing worker id")?;
        let w = self.workers.get_mut(id).ok_or("unknown worker")?;
        let total = v["conflicts"].as_u64().ok_or("missing conflicts")?;
        if !w.busy || total < w.conflicts {
            return Err("unexpected step report".into());
        }
        w.busy = false;
        w.conflicts = total;
        match v["outcome"].as_str() {
            Some("model") => self.pool.record(wire.answer(&v["model"])?),
            Some("closed") => self.work.complete(w.path.take().unwrap(), total - w.start),
            Some("split") => {
                if self
                    .work
                    .can_donate(self.opts.threads, total, total - w.last_split, &self.opts)
                {
                    let p = wire.lit(&v["literal"])?;
                    let kind = if v["height"] == true {
                        Split::Height
                    } else {
                        Split::Edge
                    };
                    self.work.divide(w.path.as_mut().unwrap(), (p, kind));
                    w.last_split = total;
                }
            }
            Some("yield") => (),
            _ => return Err("invalid step outcome".into()),
        }
        self.pool.publish(id, &mut wire.batch(v)?);
        Ok(())
    }

    fn dispatch(&mut self, wire: &Wire) -> Reply {
        let count = self.pool.answers.len();
        let finished = count >= self.opts.max || self.work.pending == 0;
        let mut jobs = vec![];
        if !finished {
            for (id, w) in self.workers.iter_mut().enumerate() {
                if w.busy {
                    continue;
                }
                if w.path.is_none() {
                    let Some(path) = self.work.claim() else {
                        continue;
                    };
                    w.path = Some(path);
                    w.cube = self.next_cube;
                    self.next_cube += 1;
                    w.start = w.conflicts;
                    w.last_split = w.start;
                }
                let mut batch = Batch::default();
                w.exchange.receive(&self.pool, &mut batch);
                let probe = self.work.can_donate(
                    self.opts.threads,
                    w.conflicts,
                    w.conflicts - w.last_split,
                    &self.opts,
                );
                let path: Vec<_> = w
                    .path
                    .as_ref()
                    .unwrap()
                    .iter()
                    .copied()
                    .map(encode)
                    .collect();
                let blockers: Vec<_> = batch.answers.iter().map(encode_answer).collect();
                jobs.push(
                    object! {op:"step", id:id, cube:w.cube, path:path, probe:probe,
                    blockers:blockers, clauses:encode_clauses(&batch)},
                );
                w.busy = true;
            }
        }
        if !finished && !self.workers.iter().any(|w| w.busy) {
            return Err("no worker assigned to a pending partition".into());
        }
        let mut result = object! {
            jobs:jobs, finished:finished, answers:count, done:self.work.sizes.len(),
            initial:self.initial, total:self.work.splits+1, shared:self.pool.shared(),
            conflicts:self.workers.iter().map(|w| w.conflicts).sum::<u64>()
        };
        if count > self.sent_answers {
            let a = &self.pool.answers[0];
            result["answer"] = json::parse(&answer_json(
                &a.horizontal,
                &a.vertical,
                wire.width,
                wire.height,
                0,
            ))
            .map_err(|e| e.to_string())?;
            self.sent_answers = count;
        }
        Ok(result)
    }
}

#[cfg(target_family = "wasm")]
thread_local! {
    static SESSION: std::cell::RefCell<Option<Session>> = const { std::cell::RefCell::new(None) };
}

// One session per wasm instance. Reinitialization drops the previous model.
// The reply uses the same length-prefixed, module-owned storage as the cube ABI.
#[cfg(target_family = "wasm")]
#[no_mangle]
pub unsafe extern "C" fn numlin_coop(
    url: *const u8,
    len: usize,
    input: *const u8,
    input_len: usize,
) -> *const u8 {
    let result = SESSION.with(|cell| -> Reply {
        let text = std::str::from_utf8(std::slice::from_raw_parts(input, input_len))
            .map_err(|_| "invalid message UTF-8")?;
        let v = json::parse(text).map_err(|e| e.to_string())?;
        let mut state = cell.borrow_mut();
        if v["op"] == "init" {
            let url = std::str::from_utf8(std::slice::from_raw_parts(url, len))
                .map_err(|_| "invalid URL UTF-8")?;
            let session = Session::new(url, &v)?;
            let hash = format!("{:016x}", session.solver.encoding_fingerprint());
            *state = Some(session);
            Ok(object! {hash:hash})
        } else {
            state
                .as_mut()
                .ok_or("missing cooperative session")?
                .handle(&v)
        }
    });
    crate::numlin_web::reply(result.map(|r| r.dump()))
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::numlin_coop::tests::gadgets;
    use cspuz_rs_puzzles::puzzles::numlin::{
        enumerate_answers_numlin_with_options, serialize_problem,
    };
    use std::collections::VecDeque;

    fn keys(answers: &[Answer]) -> Vec<String> {
        let mut values: Vec<_> = answers.iter().map(encode_answer).collect();
        values.sort();
        values
    }

    fn simulate(url: &str, threads: usize, cubes: usize, max: usize) -> Coordinator {
        let mut instances: Vec<_> = (0..threads)
            .map(|id| {
                Session::new(
                    url,
                    &object! {
                        id:id, threads:threads, cubes:cubes, check:true, interval:1,
                        split_warmup:0, split_after:1
                    },
                )
                .unwrap()
            })
            .collect();
        // For the exhaustive coverage test keep enumerating beyond the web cap.
        instances[0].coordinator.as_mut().unwrap().opts.max = max;
        let hashes: Vec<_> = instances
            .iter()
            .map(|s| format!("{:016x}", s.solver.encoding_fingerprint()))
            .collect();
        let mut pending = VecDeque::new();
        let mut next = object! {op:"start", hashes:hashes};
        for _ in 0..100_000 {
            let reply = instances[0].handle(&next).unwrap();
            if reply["finished"] == true {
                let team = instances[0].coordinator.take().unwrap();
                if team.pool.answers.len() < max {
                    assert_eq!(team.work.pending, 0);
                    assert_eq!(team.work.sizes.len(), team.work.splits + 1);
                    assert_eq!(
                        team.work.sizes.iter().sum::<u64>(),
                        reply["conflicts"].as_u64().unwrap()
                    );
                }
                return team;
            }
            for job in reply["jobs"].members().rev() {
                let id = job["id"].as_usize().unwrap();
                let message = json::parse(&job.dump()).unwrap();
                let mut report = instances[id].handle(&message).unwrap();
                report["id"] = id.into();
                report["op"] = "sync".into();
                pending.push_back(json::parse(&report.dump()).unwrap());
            }
            next = pending
                .pop_front()
                .expect("no live search with work outstanding");
        }
        panic!("message loop did not terminate");
    }

    #[test]
    fn messages_match_native_and_single_flow() {
        for (board, count) in [
            (vec![vec![Some(1), Some(2)], vec![Some(2), Some(1)]], 0),
            (vec![vec![Some(1), None, Some(1)]], 1),
            (vec![vec![Some(1)], vec![None], vec![Some(1)]], 1),
            (gadgets(1), 2),
        ] {
            let url = serialize_problem(&board).unwrap();
            let opts = Options {
                mode: Mode::Adaptive,
                threads: 3,
                ..Options::default()
            };
            let single = enumerate_answers_numlin_with_options(
                &board,
                2,
                &[],
                NumlinOptions {
                    flow: Flow::On,
                    ..opts.model
                },
            );
            assert_eq!(single.len(), count);
            assert_eq!(keys(&single), keys(&solve(&board, &opts).0.pool.answers));
            for threads in [1, 3] {
                assert_eq!(
                    keys(&single),
                    keys(&simulate(&url, threads, 0, 2).pool.answers)
                );
            }
        }
    }

    #[test]
    fn messages_cover_both_children_after_donation() {
        let board = gadgets(4);
        let url = serialize_problem(&board).unwrap();
        let expected = enumerate_answers_numlin_with_options(
            &board,
            1000,
            &[],
            NumlinOptions {
                flow: Flow::On,
                ..NumlinOptions::default()
            },
        );
        assert!(expected.len() >= 16);
        let mut donations = 0;
        for cubes in [1, 2, 8] {
            let team = simulate(&url, 3, cubes, 1000);
            donations += team.work.splits + 1 - team.initial;
            assert_eq!(keys(&expected), keys(&team.pool.answers));
        }
        assert!(donations > 0);
    }

    #[test]
    fn reject_different_encodings_and_invalid_literals() {
        let mut s = Session::new("p?numlin/2/2/1h1", &object! {id:0,threads:2}).unwrap();
        let hash = format!("{:016x}", s.solver.encoding_fingerprint());
        assert!(s
            .handle(&object! {op:"start", hashes:[hash, "wrong"]})
            .is_err());
        assert!(s
            .handle(&object! {op:"step", path:[999999999], clauses:[], blockers:[]})
            .is_err());
        assert!(s.wire.answer(&"10".into()).is_err());
    }
}
