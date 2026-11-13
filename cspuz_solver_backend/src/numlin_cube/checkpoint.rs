use cspuz_rs::graph::BoolGridEdgesModel;
use crate::cubes::Cube;
use json::JsonValue;
use std::collections::{BTreeMap, BTreeSet};
use std::fs::{File, OpenOptions};
use std::io::{BufRead, BufReader, Write};
use std::time::Instant;

pub fn header(
    cubes: &[Cube],
    width: usize,
    height: usize,
    transform: usize,
    max: usize,
) -> JsonValue {
    let mut hash = 0xcbf2_9ce4_8422_2325u64;
    for cube in cubes {
        let mut feed = |s: &str| {
            for b in s.bytes() {
                hash = (hash ^ u64::from(b)).wrapping_mul(0x100_0000_01b3);
            }
        };
        for &(y, x, v) in &cube.edges {
            feed(&format!("{y},{x},{};", u8::from(v)));
        }
        feed(&format!("|{}\n", cube.next));
    }
    json::object! {type:"header",version:1,width:width,height:height,transform:transform,
    max:max,cubes:cubes.len(),cubes_hash:format!("{hash:016x}")}
}

pub struct Checkpoint {
    file: File,
    pub done: BTreeMap<usize, usize>,
    pub answer: Option<BoolGridEdgesModel>,
    pub first: Option<f64>,
    pub prior: f64,
    pub session: usize,
    pub started: Instant,
    resumed: bool,
    previous: BTreeMap<usize, f64>,
    starts: BTreeSet<usize>,
}

fn integer(row: &JsonValue, key: &str) -> Result<usize, String> {
    row[key].as_usize().ok_or_else(|| format!("invalid {key}"))
}
fn seconds(row: &JsonValue, key: &str) -> Result<f64, String> {
    row[key]
        .as_f64()
        .filter(|s| s.is_finite() && *s >= 0.0)
        .ok_or_else(|| format!("invalid {key}"))
}

impl Checkpoint {
    pub fn open(path: &str, expected: &JsonValue, started: Instant) -> Result<Self, String> {
        let created;
        let file = match OpenOptions::new()
            .read(true)
            .append(true)
            .create_new(true)
            .open(path)
        {
            Ok(file) => {
                created = true;
                file
            }
            Err(e) if e.kind() == std::io::ErrorKind::AlreadyExists => {
                created = false;
                OpenOptions::new()
                    .read(true)
                    .append(true)
                    .open(path)
                    .map_err(|e| e.to_string())?
            }
            Err(e) => return Err(e.to_string()),
        };
        let mut cp = Self {
            file,
            done: BTreeMap::new(),
            answer: None,
            first: None,
            prior: 0.0,
            session: 1,
            started,
            resumed: !created,
            previous: BTreeMap::new(),
            starts: BTreeSet::new(),
        };
        if created {
            cp.append(expected).map_err(|e| e.to_string())?;
            println!("checkpoint: {path} (new)");
            return Ok(cp);
        }
        let (w, h) = (integer(expected, "width")?, integer(expected, "height")?);
        let mut times = BTreeMap::<usize, f64>::new();
        let mut starts = BTreeMap::new();
        let mut reader = BufReader::new(cp.file.try_clone().map_err(|e| e.to_string())?);
        let mut offset = 0u64;
        let mut line_no = 0;
        let mut repair_tail = None;
        let mut add_newline = false;
        loop {
            let mut bytes = Vec::new();
            let len = reader
                .read_until(b'\n', &mut bytes)
                .map_err(|e| e.to_string())?;
            if len == 0 {
                break;
            }
            line_no += 1;
            let parsed = std::str::from_utf8(&bytes)
                .ok()
                .and_then(|s| json::parse(s).ok());
            let row = match parsed {
                Some(row) => row,
                None if reader.fill_buf().map_err(|e| e.to_string())?.is_empty() => {
                    repair_tail = Some(offset);
                    break;
                }
                None => return Err(format!("corrupt JSON at line {line_no}")),
            };
            if line_no == 1 {
                for key in [
                    "type",
                    "version",
                    "width",
                    "height",
                    "transform",
                    "max",
                    "cubes",
                    "cubes_hash",
                ] {
                    if row[key] != expected[key] {
                        return Err(format!("header {key} mismatch: file {}, current {}; use the same --threads and options (同じ --threads と同じオプションで再開してください)", row[key], expected[key]));
                    }
                }
            } else {
                let result: Result<(), String> = (|| {
                    match row["type"].as_str() {
                        Some("start") => {
                            let id = integer(&row, "cube")?;
                            if id >= integer(expected, "cubes")? {
                                return Err("start cube out of range".into());
                            }
                            let session = integer(&row, "session")?;
                            let elapsed = seconds(&row, "t")?;
                            if starts.insert((session, id), elapsed).is_some() {
                                return Err("duplicate start cube in session".into());
                            }
                            times
                                .entry(session)
                                .and_modify(|v| *v = v.max(elapsed))
                                .or_insert(elapsed);
                        }
                        Some("done") => {
                            let id = integer(&row, "cube")?;
                            let answers = integer(&row, "answers")?;
                            if id >= integer(expected, "cubes")?
                                || answers > integer(expected, "max")?
                            {
                                return Err("done cube/answers out of range".into());
                            }
                            if cp.done.insert(id, answers).is_some() {
                                return Err("duplicate done cube".into());
                            }
                            let session = integer(&row, "session")?;
                            let elapsed = seconds(&row, "t")?;
                            times
                                .entry(session)
                                .and_modify(|v| *v = v.max(elapsed))
                                .or_insert(elapsed);
                        }
                        Some("time") => {
                            let session = integer(&row, "session")?;
                            let elapsed = seconds(&row, "elapsed")?;
                            times
                                .entry(session)
                                .and_modify(|v| *v = v.max(elapsed))
                                .or_insert(elapsed);
                        }
                        Some("first") => {
                            if cp.first.is_some() {
                                return Err("duplicate first".into());
                            }
                            cp.first = Some(seconds(&row, "elapsed_total")?);
                        }
                        Some("answer") => {
                            if cp.answer.is_some() || !row["edges"].is_array() {
                                return Err("invalid/duplicate answer".into());
                            }
                            let mut answer = BoolGridEdgesModel {
                                horizontal: vec![vec![false; w.saturating_sub(1)]; h],
                                vertical: vec![vec![false; w]; h.saturating_sub(1)],
                            };
                            let mut seen = std::collections::HashSet::new();
                            for edge in row["edges"].members() {
                                let y = edge[0].as_usize().ok_or("invalid answer y")?;
                                let x = edge[1].as_usize().ok_or("invalid answer x")?;
                                let v = edge[2]
                                    .as_bool()
                                    .or_else(|| edge[2].as_u8().filter(|v| *v <= 1).map(|v| v == 1))
                                    .ok_or("invalid answer v")?;
                                if edge.len() != 3 || !seen.insert((y, x)) {
                                    return Err("invalid/duplicate answer edge".into());
                                }
                                let cell = match (y % 2, x % 2) {
                                    (0, 1) => answer
                                        .horizontal
                                        .get_mut(y / 2)
                                        .and_then(|r| r.get_mut(x / 2)),
                                    (1, 0) => answer
                                        .vertical
                                        .get_mut(y / 2)
                                        .and_then(|r| r.get_mut(x / 2)),
                                    _ => None,
                                }
                                .ok_or("answer edge out of range")?;
                                *cell = v;
                            }
                            if seen.len() != h * w.saturating_sub(1) + w * h.saturating_sub(1) {
                                return Err("incomplete answer edges".into());
                            }
                            cp.answer = Some(answer);
                        }
                        _ => return Err("unknown record type".into()),
                    }
                    Ok(())
                })();
                result.map_err(|e| format!("line {line_no}: {e}"))?;
            }
            offset += len as u64;
            add_newline = !bytes.ends_with(b"\n");
        }
        if offset == 0 {
            return Err("missing checkpoint header".into());
        }
        // Only discard the uncommitted, malformed tail; valid records remain append-only.
        if let Some(len) = repair_tail {
            eprintln!("warning: checkpoint {path}: ignoring incomplete final line {line_no}");
            cp.file.set_len(len).map_err(|e| e.to_string())?;
            cp.file.sync_data().map_err(|e| e.to_string())?;
        } else if add_newline {
            cp.file
                .write_all(b"\n")
                .and_then(|_| cp.file.flush())
                .and_then(|_| cp.file.sync_data())
                .map_err(|e| e.to_string())?;
        }
        cp.session = times
            .keys()
            .next_back()
            .copied()
            .unwrap_or(0)
            .checked_add(1)
            .ok_or("session overflow")?;
        cp.prior = times.values().sum();
        for ((session, id), start) in starts {
            if !cp.done.contains_key(&id) {
                *cp.previous.entry(id).or_default() += times[&session] - start;
            }
        }
        Ok(cp)
    }

    pub fn report_resume(&self, path: &str, cubes: usize, resplit: usize) {
        if self.resumed {
            println!(
                "checkpoint: {path} resumed {}/{} cubes, {} answers, prior elapsed {:.3} s, session {}, resplit {resplit} cubes",
                self.done.len(), cubes, self.done.values().sum::<usize>(), self.prior, self.session
            );
        }
    }

    pub fn resume_splits(&self, threshold: f64) -> Vec<(usize, f64)> {
        if threshold == 0.0 {
            return Vec::new();
        }
        let mut cubes: Vec<_> = self
            .previous
            .iter()
            .filter(|(_, &spent)| spent >= threshold)
            .map(|(&id, &spent)| (id, spent))
            .collect();
        cubes.sort_by(|a, b| b.1.total_cmp(&a.1).then(a.0.cmp(&b.0)));
        cubes
    }

    fn append(&mut self, row: &JsonValue) -> std::io::Result<()> {
        writeln!(self.file, "{}", row.dump())?;
        self.file.flush()?;
        self.file.sync_data()
    }
    fn record(&mut self, row: JsonValue) {
        if let Err(e) = self.append(&row) {
            eprintln!("checkpoint write failed: {e}");
            std::process::exit(2);
        }
    }
    pub fn start(&mut self, id: usize) {
        if self.starts.insert(id) {
            self.record(json::object! {type:"start",cube:id,
            t:self.started.elapsed().as_secs_f64(),session:self.session});
        }
    }
    pub fn done(&mut self, id: usize, answers: usize) {
        if self.done.contains_key(&id) {
            return;
        }
        self.record(json::object! {type:"done",cube:id,answers:answers,
        t:self.started.elapsed().as_secs_f64(),session:self.session});
        self.done.insert(id, answers);
    }
    pub fn time(&mut self) {
        self.record(json::object! {type:"time",session:self.session,elapsed:self.started.elapsed().as_secs_f64()});
    }
    /// Record the first solution's time; the answer itself when the caller has it (solutions
    /// counted by a split phase carry no model, so only the time is recorded for them).
    pub fn first(&mut self, answer: Option<&BoolGridEdgesModel>) {
        if let (None, Some(answer)) = (&self.answer, answer) {
            let mut edges = Vec::new();
            for (y, row) in answer.horizontal.iter().enumerate() {
                for (x, &v) in row.iter().enumerate() {
                    edges.push(json::array![2 * y, 2 * x + 1, v]);
                }
            }
            for (y, row) in answer.vertical.iter().enumerate() {
                for (x, &v) in row.iter().enumerate() {
                    edges.push(json::array![2 * y + 1, 2 * x, v]);
                }
            }
            self.record(json::object! {type:"answer",edges:edges});
            self.answer = Some(answer.clone());
        }
        if self.first.is_none() {
            let total = self.prior + self.started.elapsed().as_secs_f64();
            self.record(json::object! {type:"first",elapsed_total:total});
            self.first = Some(total);
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn previous_work_sums_session_maxima_and_excludes_completed_cubes() {
        let path = std::env::temp_dir().join(format!(
            "numlin-checkpoint-previous-{}.jsonl",
            std::process::id()
        ));
        let path = path.to_str().unwrap();
        let _ = std::fs::remove_file(path);
        let cubes = vec![
            Cube {
                edges: vec![],
                next: 0,
                weight: 0.0
            };
            5
        ];
        let expected = header(&cubes, 2, 2, 0, 2);
        let mut cp = Checkpoint::open(path, &expected, Instant::now()).unwrap();
        for row in [
            json::object! {type:"start",cube:0,t:2,session:1},
            json::object! {type:"start",cube:1,t:5,session:1},
            json::object! {type:"start",cube:4,t:1,session:1},
            json::object! {type:"done",cube:4,answers:0,t:20,session:1},
            json::object! {type:"time",elapsed:10,session:1},
            json::object! {type:"time",elapsed:1,session:1},
            json::object! {type:"start",cube:0,t:3,session:3},
            json::object! {type:"start",cube:2,t:6,session:3},
            json::object! {type:"time",elapsed:15,session:3},
            json::object! {type:"start",cube:3,t:40,session:5},
            json::object! {type:"done",cube:1,answers:1,t:1,session:6},
        ] {
            cp.record(row);
        }
        drop(cp);
        let mut cp = Checkpoint::open(path, &expected, Instant::now()).unwrap();
        assert_eq!(cp.prior, 76.0);
        assert_eq!(cp.session, 7);
        assert_eq!(cp.previous, BTreeMap::from([(0, 30.0), (2, 9.0), (3, 0.0)]));
        assert_eq!(cp.resume_splits(9.0), [(0, 30.0), (2, 9.0)]);
        assert_eq!(cp.resume_splits(10.0), [(0, 30.0)]);
        assert!(cp.resume_splits(0.0).is_empty());
        assert!(cp.resume_splits(31.0).is_empty());
        cp.start(0);
        cp.start(0);
        cp.time();
        drop(cp);
        let records: Vec<_> = std::fs::read_to_string(path)
            .unwrap()
            .lines()
            .map(|line| json::parse(line).unwrap())
            .collect();
        let starts: Vec<_> = records
            .iter()
            .filter(|r| r["type"] == "start" && r["session"] == 7)
            .collect();
        assert_eq!(starts.len(), 1);
        let elapsed = records.last().unwrap()["elapsed"].as_f64().unwrap();
        let start = starts[0]["t"].as_f64().unwrap();
        let cp = Checkpoint::open(path, &expected, Instant::now()).unwrap();
        assert_eq!(cp.previous[&0], 30.0 + (elapsed - start));
        drop(cp);
        std::fs::remove_file(path).unwrap();
    }

    #[test]
    fn session_time_uses_each_sessions_maximum_and_restores_answer() {
        let path = std::env::temp_dir().join(format!(
            "numlin-checkpoint-clock-{}.jsonl",
            std::process::id()
        ));
        let path = path.to_str().unwrap();
        let _ = std::fs::remove_file(path);
        let expected = header(
            &[Cube {
                edges: vec![],
                next: 0,
                weight: 0.0,
            }],
            2,
            2,
            0,
            2,
        );
        let answer = BoolGridEdgesModel {
            horizontal: vec![vec![true], vec![false]],
            vertical: vec![vec![false, true]],
        };
        let mut cp = Checkpoint::open(path, &expected, Instant::now()).unwrap();
        cp.first(Some(&answer));
        cp.record(json::object! {type:"done",cube:0,answers:2,t:7,session:1});
        cp.record(json::object! {type:"time",elapsed:5,session:1});
        cp.record(json::object! {type:"time",elapsed:11,session:3});
        drop(cp);
        let mut cp = Checkpoint::open(path, &expected, Instant::now()).unwrap();
        assert_eq!(cp.prior, 18.0);
        assert_eq!(cp.session, 4);
        assert_eq!(cp.done.get(&0), Some(&2));
        assert_eq!(cp.answer.as_ref(), Some(&answer));
        let first = cp.first;
        cp.first(Some(&answer));
        cp.done(0, 2);
        cp.time();
        drop(cp);
        let records: Vec<_> = std::fs::read_to_string(path)
            .unwrap()
            .lines()
            .map(|l| json::parse(l).unwrap())
            .collect();
        assert_eq!(records.iter().filter(|r| r["type"] == "answer").count(), 1);
        assert_eq!(records.iter().filter(|r| r["type"] == "first").count(), 1);
        assert_eq!(records.iter().filter(|r| r["type"] == "done").count(), 1);
        assert_eq!(
            records.iter().find(|r| r["type"] == "first").unwrap()["elapsed_total"].as_f64(),
            first
        );
        std::fs::remove_file(path).unwrap();
    }
}
