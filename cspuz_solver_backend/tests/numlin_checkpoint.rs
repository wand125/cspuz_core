use json::JsonValue;
use std::path::{Path, PathBuf};
use std::process::{Command, Output};

struct TempDir(PathBuf);
impl TempDir {
    fn new(name: &str) -> Self {
        let p =
            std::env::temp_dir().join(format!("numlin-checkpoint-{}-{name}", std::process::id()));
        std::fs::create_dir_all(&p).unwrap();
        Self(p)
    }
    fn file(&self, name: &str) -> PathBuf {
        self.0.join(name)
    }
}
impl Drop for TempDir {
    fn drop(&mut self) {
        std::fs::remove_dir_all(&self.0).unwrap();
    }
}
fn invoke(threads: &str, path: Option<&Path>, extra: &[&str], url: &str) -> Output {
    let mut cmd = Command::new(env!("CARGO_BIN_EXE_numlin_sat_cube"));
    cmd.args([
        "--threads",
        threads,
        "--balance",
        "0",
        "--cubes",
        "8",
        "--no-steal",
    ]);
    if let Some(path) = path {
        cmd.arg("--checkpoint").arg(path);
    }
    cmd.args(extra).arg(url).output().unwrap()
}
fn success(out: &Output) -> String {
    assert!(
        out.status.success(),
        "stdout {}\nstderr {}",
        String::from_utf8_lossy(&out.stdout),
        String::from_utf8_lossy(&out.stderr)
    );
    String::from_utf8(out.stdout.clone()).unwrap()
}
fn rows(path: &Path) -> Vec<JsonValue> {
    std::fs::read_to_string(path)
        .unwrap()
        .lines()
        .map(|s| json::parse(s).unwrap())
        .collect()
}
fn write_rows(path: &Path, rows: &[JsonValue]) {
    std::fs::write(
        path,
        rows.iter().map(|r| r.dump() + "\n").collect::<String>(),
    )
    .unwrap();
}
fn done(rows: &[JsonValue]) -> Vec<usize> {
    rows.iter()
        .filter(|r| r["type"] == "done")
        .map(|r| r["cube"].as_usize().unwrap())
        .collect()
}

#[test]
fn checkpoint_resplits_previous_work_before_dispatch() {
    let url = include_str!("fixtures/urls.txt")
        .lines()
        .find_map(|l| l.strip_prefix("ex3 "))
        .unwrap();
    for threads in ["1", "4"] {
        let dir = TempDir::new(&format!("resume-split-{threads}"));
        let full = dir.file("full.jsonl");
        let plain = success(&invoke(threads, None, &[], url));
        let expected = plain
            .lines()
            .find(|l| l.starts_with("solutions (up to"))
            .unwrap();
        success(&invoke(threads, Some(&full), &[], url));
        let original = rows(&full);
        let n = original[0]["cubes"].as_usize().unwrap();
        assert!(n >= 2);
        let starts: Vec<_> = original.iter().filter(|r| r["type"] == "start").collect();
        assert_eq!(starts.len(), n);
        assert_eq!(
            starts
                .iter()
                .map(|r| r["cube"].as_usize().unwrap())
                .collect::<std::collections::HashSet<_>>()
                .len(),
            n
        );
        let mut partial: Vec<_> = original
            .iter()
            .filter(|r| r["type"] != "done" || r["cube"].as_usize().unwrap() >= 2)
            .cloned()
            .collect();
        partial.extend([
            json::object! {type:"start",cube:0,t:100,session:2},
            json::object! {type:"start",cube:1,t:0,session:2},
            json::object! {type:"time",elapsed:1100,session:2},
        ]);
        for (name, args, split) in [
            ("default", vec!["--heavy-steal-secs", "1000"], true),
            (
                "override",
                vec![
                    "--resume-split-secs",
                    "1000",
                    "--heavy-steal-secs",
                    "999999",
                ],
                true,
            ),
            (
                "parts",
                vec!["--resume-split-secs", "1000", "--heavy-steal-parts", "24"],
                true,
            ),
            (
                "disabled",
                vec!["--heavy-steal-secs", "1000", "--resume-split-secs", "0"],
                false,
            ),
        ] {
            let path = dir.file(&format!("{name}.jsonl"));
            write_rows(&path, &partial);
            let out = invoke(threads, Some(&path), &args, url);
            let stdout = success(&out);
            assert!(stdout.contains(expected), "{stdout}");
            assert!(stdout.contains(&format!(
                "session 3, resplit {} cubes",
                if split { 2 } else { 0 }
            )));
            let split_lines: Vec<_> = stdout
                .lines()
                .filter(|l| l.starts_with("[resume-split]"))
                .collect();
            assert_eq!(split_lines.len(), if split { 2 } else { 0 });
            if split {
                assert!(split_lines[0].starts_with("[resume-split] cube 1 "));
                assert!(split_lines[1].starts_with("[resume-split] cube 0 "));
                let parts = if name == "parts" {
                    24
                } else {
                    4 * threads.parse::<usize>().unwrap()
                };
                assert!(split_lines
                    .iter()
                    .all(|l| l.ends_with(&format!("-> {parts} parts"))));
                let stderr = String::from_utf8_lossy(&out.stderr);
                let first = stderr.lines().find(|l| l.starts_with("[start]")).unwrap();
                assert!(first.contains("depth 1"), "{first}");
                assert!(first.contains("parent 1,"), "{first}");
            }
            let after = rows(&path);
            let ids = done(&after);
            assert_eq!(ids.len(), n);
            assert_eq!(
                ids.into_iter()
                    .collect::<std::collections::HashSet<_>>()
                    .len(),
                n
            );
            let mut starts: Vec<_> = after
                .iter()
                .filter(|r| r["type"] == "start" && r["session"] == 3)
                .map(|r| r["cube"].as_usize().unwrap())
                .collect();
            starts.sort_unstable();
            assert_eq!(starts, [0, 1]); // Children are never recorded, pre-split roots are.
            let again = success(&invoke(threads, Some(&path), &args, url));
            assert!(again.contains(expected));
            assert!(again.contains("resplit 0 cubes"));
            assert!(!again.contains("[resume-split]"));
        }

        // Older checkpoints without starts remain readable and cannot trigger re-splitting.
        let path = dir.file("legacy.jsonl");
        let legacy: Vec<_> = partial
            .into_iter()
            .filter(|r| r["type"] != "start")
            .collect();
        write_rows(&path, &legacy);
        let stdout = success(&invoke(threads, Some(&path), &[], url));
        assert!(stdout.contains(expected));
        assert!(stdout.contains("resplit 0 cubes"));
        assert!(!stdout.contains("[resume-split]"));
        let plain = success(&invoke(
            threads,
            None,
            &["--resume-split-secs", "0.000001"],
            url,
        ));
        assert!(plain.contains(expected));
        assert!(!plain.contains("[resume-split]"));

        // Reuse the solved fixture's model as a fully decided external cube. Its
        // resume split finds the solution and produces no children or SAT work.
        let width = original[0]["width"].as_usize().unwrap();
        let height = original[0]["height"].as_usize().unwrap();
        let edges = original.iter().find(|r| r["type"] == "answer").unwrap()["edges"].clone();
        let decided = json::object! {edges:edges,next:width*height,weight:1};
        let cubes = json::object! {width:width,height:height,direction:0,
        solutions_while_splitting:0,cubes:vec![decided]};
        let cube_path = dir.file("decided.json");
        std::fs::write(&cube_path, cubes.dump()).unwrap();
        let path = dir.file("exhausted.jsonl");
        let args = [
            "--cubes-file",
            cube_path.to_str().unwrap(),
            "--resume-split-secs",
            "1",
        ];
        success(&invoke(threads, Some(&path), &args, url));
        let mut partial: Vec<_> = rows(&path)
            .into_iter()
            .filter(|r| r["type"] != "done")
            .collect();
        partial.extend([
            json::object! {type:"start",cube:0,t:0,session:2},
            json::object! {type:"time",elapsed:10,session:2},
        ]);
        write_rows(&path, &partial);
        let out = invoke(threads, Some(&path), &args, url);
        let stdout = success(&out);
        assert!(stdout.contains(expected));
        assert!(stdout.contains("resplit 1 cubes"));
        assert!(stdout
            .lines()
            .any(|l| l.starts_with("[resume-split] cube 0 ") && l.ends_with("-> 0 parts")));
        assert!(!String::from_utf8_lossy(&out.stderr).contains("[start]"));
        let after = rows(&path);
        assert_eq!(done(&after), [0]);
        let resolved = after.iter().find(|r| r["type"] == "done").unwrap();
        assert_eq!(resolved["answers"], 1);
        assert_eq!(resolved["session"], 3);
    }
}

#[test]
fn checkpoint_roundtrip_and_recovery() {
    let url = include_str!("fixtures/urls.txt")
        .lines()
        .find_map(|l| l.strip_prefix("ex3 "))
        .unwrap();
    for threads in ["1", "4"] {
        let dir = TempDir::new(threads);
        let full = dir.file("full.jsonl");
        let plain = success(&invoke(threads, None, &[], url));
        let expected = plain
            .lines()
            .find(|l| l.starts_with("solutions (up to"))
            .unwrap();
        assert_eq!(plain.matches("first solution: elapsed").count(), 1);
        let output = success(&invoke(threads, Some(&full), &[], url));
        assert!(output.contains(expected));
        assert!(output.contains("(new)"));
        assert_eq!(output.matches("first solution: elapsed").count(), 1);
        let original = rows(&full);
        let n = original[0]["cubes"].as_usize().unwrap();
        assert!(n >= 2);
        assert_eq!(done(&original).len(), n);
        assert_eq!(original.iter().filter(|r| r["type"] == "answer").count(), 1);
        assert_eq!(original.iter().filter(|r| r["type"] == "first").count(), 1);
        // Independent Python calculation from the public cube dump.
        let dump = dir.file("dump.json");
        let dump_arg = dump.to_str().unwrap();
        success(&invoke(threads, None, &["--dump-cubes", dump_arg], url));
        let hash = Command::new("python3").args(["-c", "import json,sys; d=json.load(open(sys.argv[1])); h=0xcbf29ce484222325\nfor c in d['cubes']:\n for b in (''.join(f'{y},{x},{int(v)};' for y,x,v in c['edges'])+f\"|{c['next']}\\n\").encode(): h=((h^b)*0x100000001b3)&((1<<64)-1)\nprint(f'{h:016x}')", dump_arg]).output().unwrap();
        assert!(hash.status.success());
        assert_eq!(
            String::from_utf8(hash.stdout).unwrap().trim(),
            original[0]["cubes_hash"].as_str().unwrap()
        );
        let partial = dir.file("partial.jsonl");
        let k = n / 2;
        let mut kept = 0;
        let subset: Vec<_> = original
            .iter()
            .filter(|r| {
                if r["type"] != "done" {
                    return true;
                }
                kept += 1;
                kept <= k
            })
            .cloned()
            .collect();
        write_rows(&partial, &subset);
        let resumed = success(&invoke(threads, Some(&partial), &[], url));
        assert!(resumed.contains(expected));
        assert!(resumed.contains(&format!("resumed {k}/{n} cubes")));
        assert!(!resumed.contains("first solution:"));
        let after = rows(&partial);
        let ids = done(&after);
        assert_eq!(ids.len(), n);
        assert_eq!(
            ids.iter().collect::<std::collections::HashSet<_>>().len(),
            n
        );
        assert_eq!(
            after
                .iter()
                .filter(|r| r["type"] == "done" && r["session"] == 2)
                .count(),
            n - k
        );
        let complete = success(&invoke(threads, Some(&partial), &[], url));
        assert!(complete.contains(expected));
        assert!(complete.contains("cubes solved: 0"));
        assert!(!complete.contains("first solution:"));
        assert_eq!(done(&rows(&partial)).len(), n);
        // Parse failure at EOF is repaired once, including a torn UTF-8 sequence.
        use std::io::Write;
        std::fs::OpenOptions::new()
            .append(true)
            .open(&partial)
            .unwrap()
            .write_all(b"{\"type\":\"done\",\"t\":\"\xff")
            .unwrap();
        let recovered = invoke(threads, Some(&partial), &[], url);
        assert!(success(&recovered).contains(expected));
        assert_eq!(
            String::from_utf8_lossy(&recovered.stderr)
                .matches("warning:")
                .count(),
            1
        );
        assert_eq!(done(&rows(&partial)).len(), n);
        success(&invoke(threads, Some(&partial), &[], url));
        for key in [
            "version",
            "width",
            "height",
            "transform",
            "max",
            "cubes",
            "cubes_hash",
        ] {
            let bad = dir.file("bad.jsonl");
            let mut altered = original.clone();
            altered[0][key] = if key == "cubes_hash" {
                "0000000000000000".into()
            } else {
                999.into()
            };
            write_rows(&bad, &altered);
            let out = invoke(threads, Some(&bad), &[], url);
            assert_eq!(out.status.code(), Some(2));
            assert!(String::from_utf8_lossy(&out.stderr).contains(key));
        }
        let bad = dir.file("middle.jsonl");
        std::fs::write(
            &bad,
            original[0].dump() + "\n{broken\n" + &original[1].dump() + "\n",
        )
        .unwrap();
        assert_eq!(invoke(threads, Some(&bad), &[], url).status.code(), Some(2));
    }
}

#[test]
fn checkpoint_multiple_answers_and_max_resume() {
    for threads in ["1", "4"] {
        let dir = TempDir::new(&format!("multi-{threads}"));
        let path = dir.file("multi.jsonl");
        let args = ["--cubes", "1", "--rules", "off", "--max", "2"];
        let url = "p?numlin/5/5/2k31n13g2k";
        let plain = success(&invoke(threads, None, &args, url));
        assert!(plain.contains("solutions (up to 2): 2"));
        assert!(
            success(&invoke(threads, Some(&path), &args, url)).contains("solutions (up to 2): 2")
        );
        let records = rows(&path);
        let total: usize = records
            .iter()
            .filter(|r| r["type"] == "done")
            .map(|r| r["answers"].as_usize().unwrap())
            .sum();
        assert_eq!(total, 2);
        let again = invoke(threads, Some(&path), &args, url);
        assert!(success(&again).contains("cubes solved: 0"));
        assert!(!String::from_utf8_lossy(&again.stderr).contains("[start]"));
    }
}

#[test]
fn checkpoint_stolen_children_and_cutoff_settle_only_initial_cube() {
    let dir = TempDir::new("steal");
    let path = dir.file("stolen.jsonl");
    let url = include_str!("fixtures/urls.txt")
        .lines()
        .find_map(|l| l.strip_prefix("ex3 "))
        .unwrap();
    let out = Command::new(env!("CARGO_BIN_EXE_numlin_sat_cube"))
        .args([
            "--threads",
            "4",
            "--balance",
            "0",
            "--cubes",
            "1",
            "--steal-min",
            "0",
            "--parent-cutoff",
            "0.000001",
            "--checkpoint",
        ])
        .arg(&path)
        .arg(url)
        .output()
        .unwrap();
    assert!(success(&out).contains("solutions (up to 2): 1"));
    assert!(String::from_utf8_lossy(&out.stderr).contains("[steal]"));
    let records = rows(&path);
    assert_eq!(done(&records), [0]);
    assert_eq!(
        records.iter().find(|r| r["type"] == "done").unwrap()["answers"],
        1
    );
}

#[test]
fn checkpoint_solution_completed_during_generation() {
    let dir = TempDir::new("generation");
    let path = dir.file("generated.jsonl");
    let url = "p?numlin/2/2/1h1";
    let first = success(&invoke("1", Some(&path), &[], url));
    assert!(first.contains("solutions (up to 2): 1"));
    assert_eq!(first.matches("first solution: elapsed").count(), 1);
    let records = rows(&path);
    assert_eq!(records[0]["cubes"], 0);
    assert!(done(&records).is_empty());
    // Solutions counted by the split phase record the time only (no model is re-enumerated).
    assert_eq!(records.iter().filter(|r| r["type"] == "answer").count(), 0);
    assert_eq!(records.iter().filter(|r| r["type"] == "first").count(), 1);
    let again = success(&invoke("1", Some(&path), &[], url));
    assert!(again.contains("cubes solved: 0"));
    assert!(!again.contains("first solution:"));
}

#[test]
fn checkpoint_short_only_and_unsatisfiable_roots() {
    for threads in ["1", "4"] {
        let dir = TempDir::new(&format!("root-outcomes-{threads}"));
        let path = dir.file("short.jsonl");
        let short_args = ["--cubes", "1", "--rules", "off", "--short-only"];
        let url = "p?numlin/5/5/2k31n13g2k";
        assert!(
            success(&invoke(threads, Some(&path), &short_args, url)).contains("short-circuit: yes")
        );
        let records = rows(&path);
        assert_eq!(done(&records), [0]);
        assert_eq!(
            records.iter().find(|r| r["type"] == "done").unwrap()["answers"],
            1
        );
        let again = success(&invoke(threads, Some(&path), &short_args, url));
        assert!(again.contains("cubes solved: 0"));
        assert!(!again.contains("first solution:"));

        let path = dir.file("unsat.jsonl");
        let args = ["--full-cover", "--rules", "off"];
        // This solver forbids the detours needed to cover this single-pair board.
        let url = "p?numlin/3/3/1m1";
        for _ in 0..2 {
            let out = invoke(threads, Some(&path), &args, url);
            assert_eq!(out.status.code(), Some(1));
            assert!(String::from_utf8_lossy(&out.stdout).contains("solutions (up to 2): 0"));
        }
        let records = rows(&path);
        assert_eq!(done(&records), [0]);
        assert_eq!(
            records.iter().find(|r| r["type"] == "done").unwrap()["answers"],
            0
        );
        assert!(!records
            .iter()
            .any(|r| r["type"] == "first" || r["type"] == "answer"));
    }
}

#[test]
fn checkpoint_estimate_only_records_normal_exit() {
    let dir = TempDir::new("estimate-only");
    let path = dir.file("estimate.jsonl");
    let url = include_str!("fixtures/urls.txt")
        .lines()
        .find_map(|l| l.strip_prefix("ex3 "))
        .unwrap();
    for session in 1..=2 {
        let out = invoke("1", Some(&path), &["--est-study", "1", "--est-only"], url);
        let stdout = success(&out);
        assert!(stdout.contains("est-study:"));
        assert!(stdout.contains("total elapsed (with checkpoint):"));
        assert!(!String::from_utf8_lossy(&out.stderr).contains("[start]"));
        let records = rows(&path);
        assert!(done(&records).is_empty());
        let times: Vec<_> = records.iter().filter(|r| r["type"] == "time").collect();
        assert_eq!(times.len(), session);
        assert_eq!(times.last().unwrap()["session"].as_usize(), Some(session));
    }
}
