//! Cooperative search. See NUMLIN-FORK.md for the native command line.
mod pool;
mod split;
#[cfg(test)]
mod tests;
#[cfg(any(target_family = "wasm", test))]
mod web;

pub use crate::numlin_cube::DriverResult;
use cspuz_rs::graph::BoolGridEdgesModel as Answer;
use cspuz_rs::solver::Config;
use cspuz_rs_puzzles::puzzles::numlin::{
    deserialize_problem, NumlinFlow as Flow, NumlinOptions, NumlinSatLiteral as Lit, NumlinSearch,
};
use pool::{Exchange, Pool};
use split::{Candidates, Partition};
use std::sync::{Condvar, Mutex};
use std::time::Instant;

#[derive(Clone, Copy, PartialEq, Eq)]
enum Mode {
    Race,
    Portfolio,
    Static,
    Dynamic,
    Adaptive,
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum Share {
    None,
    Edges,
    All,
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum Split {
    Edge,
    Height,
}

struct Options {
    model: NumlinOptions,
    flows: Vec<Flow>,
    threads: usize,
    max: usize,
    mode: Mode,
    share: Share,
    size: usize,
    lbd: u32,
    interval: u64,
    split_after: u64,
    split_warmup: Option<u64>,
    split: Split,
    cubes: usize,
    probes: usize,
    seed: usize,
    check: bool,
    check_answers: bool,
    quiet: bool,
    whole: bool,
    share_closed: bool,
}

impl Default for Options {
    fn default() -> Self {
        Self {
            model: NumlinOptions::default(),
            flows: vec![Flow::On],
            threads: 4,
            max: 2,
            mode: Mode::Portfolio,
            share: Share::All,
            size: 8,
            lbd: 4,
            interval: 512,
            split_after: 0,
            split_warmup: None,
            split: Split::Height,
            cubes: 0,
            probes: 128,
            seed: 0,
            check: false,
            check_answers: false,
            quiet: false,
            whole: false,
            share_closed: false,
        }
    }
}

impl Options {
    fn initial_cubes(&self, capacity: usize) -> usize {
        match (self.mode, self.cubes) {
            (Mode::Static, 0) => 2 * capacity,
            (Mode::Adaptive, 0) if capacity > 1 => 8 * capacity,
            (_, 0) => 1,
            (_, count) => count,
        }
    }

    fn flow(&self, id: usize) -> Flow {
        self.flows[id % self.flows.len()]
    }

    fn partitioned(&self) -> bool {
        matches!(self.mode, Mode::Static | Mode::Dynamic | Mode::Adaptive)
    }

    fn parse(mut args: impl Iterator<Item = String>) -> (Self, String) {
        let mut opts = Self::default();
        let mut url = None;
        while let Some(flag) = args.next() {
            let mut value = || {
                args.next()
                    .unwrap_or_else(|| panic!("missing value for {flag}"))
            };
            match flag.as_str() {
                "--threads" | "-j" => opts.threads = value().parse().unwrap(),
                "--max" => opts.max = value().parse().unwrap(),
                "--seed" => opts.seed = value().parse().unwrap(),
                "--flow" | "--flows" => {
                    opts.flows = value().split(',').map(|s| s.parse().unwrap()).collect()
                }
                "--rules" => opts.model.rules = value().parse().unwrap(),
                "--full-cover" => opts.model.full_cover = true,
                "--short-only" => opts.model.short_only = true,
                "--log-encoding" => opts.model.log_encoding = true,
                "--edges-only" => opts.model.edges_only = true,
                "--mode" => {
                    opts.mode = match value().as_str() {
                        "race" => Mode::Race,
                        "portfolio" => Mode::Portfolio,
                        "static" => Mode::Static,
                        "dynamic" => Mode::Dynamic,
                        "adaptive" => Mode::Adaptive,
                        _ => panic!("expected race, portfolio, static, dynamic or adaptive"),
                    }
                }
                "--share" => {
                    opts.share = match value().as_str() {
                        "none" => Share::None,
                        "edges" => Share::Edges,
                        "all" => Share::All,
                        _ => panic!("expected none, edges or all"),
                    }
                }
                "--split" => {
                    opts.split = match value().as_str() {
                        "edge" => Split::Edge,
                        "height" => Split::Height,
                        _ => panic!("expected edge or height"),
                    }
                }
                "--cubes" => opts.cubes = value().parse().unwrap(),
                "--probes" => opts.probes = value().parse().unwrap(),
                "--interval" => opts.interval = value().parse().unwrap(),
                "--split-after" => opts.split_after = value().parse().unwrap(),
                "--split-warmup" => opts.split_warmup = Some(value().parse().unwrap()),
                "--share-max-size" => opts.size = value().parse().unwrap(),
                "--share-max-lbd" => opts.lbd = value().parse().unwrap(),
                "--check-shared" => opts.check = true,
                "--check-answers" => opts.check_answers = true,
                "--quiet" => opts.quiet = true,
                "--whole-worker" => opts.whole = true,
                "--share-closed" => opts.share_closed = true,
                _ if !flag.starts_with('-') && url.is_none() => url = Some(flag),
                _ => panic!("unexpected argument {flag}"),
            }
        }
        if opts.model.short_only {
            opts.max = 1;
        }
        assert!(opts.max > 0 && opts.threads > 0 && opts.probes > 0);
        assert!(opts.interval > 0 && opts.interval <= i64::MAX as u64);
        assert!(
            opts.split_after == 0 || matches!(opts.mode, Mode::Dynamic | Mode::Adaptive),
            "--split-after requires dynamic or adaptive mode"
        );
        assert!(
            opts.split_warmup.is_none() || opts.mode == Mode::Adaptive,
            "--split-warmup requires adaptive mode"
        );
        assert!(
            !opts.partitioned() || opts.flows.len() == 1,
            "splits require one encoding"
        );
        assert!(
            !opts.whole || (opts.partitioned() && opts.threads > 1),
            "--whole-worker requires at least two workers and a partition"
        );
        assert!(
            !opts.share_closed || (opts.partitioned() && opts.share != Share::None),
            "--share-closed requires clause sharing and a partition"
        );
        assert!(
            opts.cubes == 0 || opts.partitioned(),
            "--cubes requires a partition"
        );
        (opts, url.expect("usage: numlin_sat_coop [--mode portfolio|race|static|dynamic|adaptive] [--threads N] [--flows on,diagonal,left,right] [--share all|edges|none] [--max M] URL"))
    }
}

struct State {
    pool: Pool,
    work: Partition,
    winner: Option<usize>,
}

struct Team {
    state: Mutex<State>,
    ready: Condvar,
}

#[derive(Default)]
struct Stats {
    conflicts: u64,
    imports: usize,
    checks: usize,
}

fn configure_seed(seed: usize) {
    if seed > 0 {
        Config::set_default(Config {
            glucose_random_seed: Some(seed as f64 * 1000.0 + 1.0),
            glucose_rnd_init_act: true,
            ..Config::default()
        });
    }
}

fn worker(id: usize, clues: &[Vec<Option<i32>>], opts: &Options, team: &Team) -> Stats {
    let flow = opts.flow(id);
    let seed = opts.seed + (0..id).filter(|&i| opts.flow(i) == flow).count();
    configure_seed(seed);
    let model = NumlinOptions { flow, ..opts.model };
    let mut solver = NumlinSearch::new(clues, model);
    let checker = opts.check.then(|| NumlinSearch::new(clues, model));
    let mixed = (0..opts.threads).any(|i| opts.flow(i) != flow);
    let same = (0..opts.threads).any(|i| i != id && opts.flow(i) == flow);
    let policy = match opts.share {
        _ if opts.mode == Mode::Race => Share::None,
        Share::All if mixed && !same => Share::Edges,
        other => other,
    };
    let mut exchange = Exchange::new(id, flow, policy, mixed, &solver, checker);
    if policy != Share::None {
        solver.set_export_limits(opts.size, opts.lbd);
    }
    let candidates = Candidates::new(&solver, opts.split, opts.probes);
    let mut path = vec![];
    let capacity = opts.threads - usize::from(opts.whole);
    let partitioned = opts.partitioned() && id < capacity;
    let mut claimed = !partitioned;
    let mut start_conflicts = 0;
    let mut last_split = 0;
    let mut private = vec![];
    {
        let mut state = team.state.lock().unwrap();
        state.pool.register(flow, &solver);
        if id == 0 && partitioned {
            let target = opts.initial_cubes(capacity);
            state.work.start(&mut solver, &candidates, target);
            team.ready.notify_all();
        }
    }
    let mut outcome: Option<Option<Answer>> = None;
    loop {
        let closed = (opts.share_closed && matches!(outcome, Some(None)) && !path.is_empty())
            .then_some(path.as_slice());
        let mut batch = exchange.export(&mut solver, closed);
        let mut state = team.state.lock().unwrap();
        if state.winner.is_some() {
            break;
        }
        if opts.mode == Mode::Race {
            // Independent control: even enumeration blockers stay private.
            let exhausted = matches!(outcome, Some(None));
            let block = matches!(outcome, Some(Some(_)));
            if let Some(Some(answer)) = outcome.take() {
                private.push(answer);
            }
            if private.len() == opts.max || exhausted {
                state.pool.answers = private;
                state.winner = Some(id);
                break;
            }
            drop(state);
            if block {
                solver.block(private.last().unwrap());
            }
        } else {
            match outcome.take() {
                Some(Some(answer)) => {
                    state.pool.record(answer);
                    if state.pool.answers.len() == opts.max {
                        state.winner = Some(id);
                    }
                }
                Some(None) => {
                    if partitioned {
                        state.work.complete(
                            std::mem::take(&mut path),
                            solver.conflicts() - start_conflicts,
                        );
                        claimed = false;
                    }
                    if !partitioned || state.work.pending == 0 {
                        state.winner = Some(id);
                    }
                }
                None => (),
            }
            if state.winner.is_some() {
                team.ready.notify_all();
                break;
            }
            state.pool.publish(id, &mut batch);
            while !claimed && state.winner.is_none() {
                if let Some(next) = state.work.claim() {
                    path = next;
                    start_conflicts = solver.conflicts();
                    last_split = start_conflicts;
                    claimed = true;
                } else {
                    state = team.ready.wait(state).unwrap();
                }
            }
            if state.winner.is_some() {
                break;
            }
            exchange.receive(&state.pool, &mut batch);
            // Allow imports even when the current branch is too young to split.
            let total = solver.conflicts();
            let age = total - last_split;
            let donate = partitioned && state.work.can_donate(capacity, total, age, opts);
            drop(state);
            exchange.install(&mut solver, batch);
            if donate {
                if let Some(p) = candidates.pick(&mut solver, &path) {
                    let mut state = team.state.lock().unwrap();
                    // The queue and finished-cube distribution can change during lookahead.
                    if state.winner.is_none() && state.work.can_donate(capacity, total, age, opts) {
                        state.work.divide(&mut path, p);
                        last_split = solver.conflicts();
                        team.ready.notify_one();
                    }
                }
            }
        }
        outcome = solver.step(&path, opts.interval);
    }
    Stats {
        conflicts: solver.conflicts(),
        imports: exchange.imports,
        checks: exchange.checks,
    }
}

fn solve(clues: &[Vec<Option<i32>>], opts: &Options) -> (State, Stats) {
    let team = Team {
        state: Mutex::new(State {
            pool: Pool::default(),
            work: Partition::new(opts.check),
            winner: None,
        }),
        ready: Condvar::new(),
    };
    let mut total = Stats::default();
    std::thread::scope(|scope| {
        let team = &team;
        let workers: Vec<_> = (0..opts.threads)
            .map(|id| {
                scope.spawn(move || {
                    // A failed assertion in a checker must also wake idle workers.
                    let guard = WakeOnPanic(team);
                    worker(id, clues, opts, guard.0)
                })
            })
            .collect();
        for handle in workers {
            let s = handle.join().unwrap();
            total.conflicts += s.conflicts;
            total.imports += s.imports;
            total.checks += s.checks;
        }
    });
    (team.state.into_inner().unwrap(), total)
}

struct WakeOnPanic<'a>(&'a Team);

impl Drop for WakeOnPanic<'_> {
    fn drop(&mut self) {
        if std::thread::panicking() {
            let mut state = self.0.state.lock().unwrap_or_else(|err| err.into_inner());
            state.winner = Some(usize::MAX);
            self.0.ready.notify_all();
        }
    }
}

/// Replay every edge of each answer in a newly built, unsplit model without
/// flow or imports. Report distances only, so logs do not expose the grids.
fn check_answers(
    clues: &[Vec<Option<i32>>],
    model: NumlinOptions,
    answers: &[Answer],
    quiet: bool,
) {
    use cspuz_rs_puzzles::puzzles::numlin::enumerate_answers_numlin_with_options;
    let base = NumlinOptions {
        flow: Flow::Off,
        ..model
    };
    let mut previous: Vec<Vec<bool>> = vec![];
    for (i, answer) in answers.iter().enumerate() {
        let mut fixed = vec![];
        for (horizontal, grid) in [(true, &answer.horizontal), (false, &answer.vertical)] {
            for (y, row) in grid.iter().enumerate() {
                for (x, &value) in row.iter().enumerate() {
                    fixed.push((horizontal, y, x, value));
                }
            }
        }
        let replay = enumerate_answers_numlin_with_options(clues, 1, &fixed, base);
        assert!(replay.first() == Some(answer), "invalid answer {}", i + 1);
        let edges: Vec<_> = fixed.iter().map(|v| v.3).collect();
        let differences: Vec<_> = previous
            .iter()
            .map(|other| edges.iter().zip(other).filter(|(a, b)| a != b).count())
            .collect();
        assert!(!differences.contains(&0), "duplicate answer {}", i + 1);
        if !quiet {
            println!(
                "verified answer {}: edge differences {differences:?}",
                i + 1
            );
        }
        previous.push(edges);
    }
}

/// Run the native cooperative driver with CLI arguments excluding the executable.
/// Use `--quiet` in a worker process. The caller can cancel by stopping that process.
/// Invalid arguments panic. A successful run returns code 0 even for zero answers.
pub fn run(args: impl Iterator<Item = String>) -> DriverResult {
    let (opts, url) = Options::parse(args);
    let problem = deserialize_problem(&url).expect("invalid URL");
    let started = Instant::now();
    let (mut state, stats) = solve(&problem, &opts);
    if opts.check_answers {
        check_answers(&problem, opts.model, &state.pool.answers, opts.quiet);
    }
    let elapsed = started.elapsed();
    if !opts.quiet {
        print_stats(&opts, &mut state, stats);
        println!("elapsed: {elapsed:.3?}");
    }
    let solutions = state.pool.answers.len();
    DriverResult {
        solutions,
        first: state.pool.answers.into_iter().next(),
        elapsed_seconds: elapsed.as_secs_f64(),
        cubes: state.work.splits + 1,
        cubes_solved: if opts.partitioned() {
            state.work.sizes.len()
        } else {
            usize::from(solutions < opts.max)
        },
        ..DriverResult::default()
    }
}

fn print_stats(opts: &Options, state: &mut State, stats: Stats) {
    let count = state.pool.answers.len();
    if opts.model.short_only {
        println!("short-circuit: {}", if count == 0 { "no" } else { "yes" });
    } else {
        println!("solutions (up to {}): {count}", opts.max);
    }
    println!("threads: {}", opts.threads);
    println!("winner: {}", state.winner.unwrap());
    println!("conflicts: {}", stats.conflicts);
    println!("shared: {}", state.pool.shared());
    println!("portable: {}", state.pool.portable);
    println!("imports: {}", stats.imports);
    println!("checks: {}", stats.checks);
    if opts.partitioned() {
        let sizes = &mut state.work.sizes;
        sizes.sort_unstable();
        println!("cubes: {}", sizes.len());
        println!("height splits: {}", state.work.height_splits);
        println!("splits: {}", state.work.splits);
        if !sizes.is_empty() {
            println!(
                "median: {}",
                (sizes[(sizes.len() - 1) / 2] + sizes[sizes.len() / 2]) as f64 / 2.0
            );
            println!("largest: {}", sizes.last().unwrap());
        }
    }
}
