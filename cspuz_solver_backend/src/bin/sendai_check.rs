//! usage: sendai_check [--variant V | --race N] URL
//!
//! Prints one line: STATUS SECONDS HASH STATS (HASH = hash of the decided borders; equal answers
//! give equal hashes).  `--race N` runs the variants 0..N side by side, one thread each, prints the
//! first result with the winning variant, and exits.
//!
//! Environment (experiments): `SENDAI_OPT` replaces the switches of the model, `SENDAI_DUMP=1`
//! prints the decided borders instead of the hash (1 = border, 0 = no border, ? = undecided),
//! `SENDAI_STAT_AT=seconds` prints the statistics of the lazy constraints once on the way.
use cspuz_rs_puzzles::puzzles::sendai;
use cspuz_solver_backend::{decode_and_solve_variant, Uniqueness};
use std::collections::hash_map::DefaultHasher;
use std::hash::{Hash, Hasher};
use std::time::Instant;

fn solve(url: &str, variant: usize, start: Instant) -> String {
    if std::env::var("SENDAI_DUMP").is_ok() {
        let (borders, clues) = sendai::deserialize_problem(url).expect("invalid url");
        let config = sendai::SendaiConfig::from_variant(variant);
        return match sendai::solve_sendai_with_config(&borders, &clues, config) {
            None => "noanswer".to_string(),
            Some(ans) => {
                let row = |r: &Vec<Option<bool>>| {
                    r.iter()
                        .map(|v| match v {
                            Some(true) => '1',
                            Some(false) => '0',
                            None => '?',
                        })
                        .collect::<String>()
                };
                let hz = ans.horizontal.iter().map(row).collect::<Vec<_>>().join("/");
                let vt = ans.vertical.iter().map(row).collect::<Vec<_>>().join("/");
                format!("answer {:.3} {hz} {vt}", start.elapsed().as_secs_f64())
            }
        };
    }
    let result = decode_and_solve_variant(url.as_bytes(), variant);
    let seconds = start.elapsed().as_secs_f64();
    match result {
        Ok(board) => {
            let status = match board.uniqueness {
                Uniqueness::NoAnswer => "noanswer",
                Uniqueness::Unique => "unique",
                Uniqueness::NonUnique => "nonunique",
                _ => "other",
            };
            let mut hasher = DefaultHasher::new();
            format!("{:?}", board).hash(&mut hasher);
            format!("{status} {seconds:.3} {:016x} {}", hasher.finish(), stats())
        }
        Err(message) => format!("error {seconds:.3} {message}"),
    }
}

fn main() {
    let mut args: Vec<String> = std::env::args().skip(1).collect();
    let url = args
        .pop()
        .expect("usage: sendai_check [--variant V | --race N] URL");
    let number = |name: &str| {
        args.iter()
            .position(|a| a == name)
            .map(|i| args[i + 1].parse::<usize>().expect("a number"))
    };
    let start = Instant::now();
    if let Ok(at) = std::env::var("SENDAI_STAT_AT") {
        let at: f64 = at.parse().unwrap();
        std::thread::spawn(move || {
            std::thread::sleep(std::time::Duration::from_secs_f64(at));
            println!("partial {at} {}", stats());
            use std::io::Write;
            std::io::stdout().flush().unwrap();
        });
    }
    match number("--race") {
        Some(n) => {
            let (sender, receiver) = std::sync::mpsc::channel();
            for variant in 0..n {
                let sender = sender.clone();
                let url = url.clone();
                std::thread::spawn(move || {
                    let line = solve(&url, variant, start);
                    let _ = sender.send(format!("{line} variant={variant}"));
                });
            }
            // The losers are abandoned: the process ends with the first result.
            println!("{}", receiver.recv().unwrap());
            use std::io::Write;
            std::io::stdout().flush().unwrap();
            std::process::exit(0);
        }
        None => println!("{}", solve(&url, number("--variant").unwrap_or(0), start)),
    }
}

fn stats() -> String {
    use sendai::STAT;
    use std::sync::atomic::Ordering::Relaxed;
    let hist = if std::env::var("SENDAI_INFO").is_ok() {
        let sizes: Vec<String> = sendai::CLOSED_HIST
            .iter()
            .map(|v| v.load(Relaxed).to_string())
            .collect();
        format!(" closed_sizes[1,2,3,4,-8,-16,-32,33+]={}", sizes.join(","))
    } else {
        String::new()
    };
    format!(
        "shape={}/{} count={}/{} few={} many={} closed={}/{} shape_s={:.1} count_s={:.1}{hist}",
        STAT[1].load(Relaxed),
        STAT[0].load(Relaxed),
        STAT[3].load(Relaxed),
        STAT[2].load(Relaxed),
        STAT[4].load(Relaxed),
        STAT[5].load(Relaxed),
        STAT[7].load(Relaxed),
        STAT[6].load(Relaxed),
        STAT[8].load(Relaxed) as f64 / 1e9,
        STAT[9].load(Relaxed) as f64 / 1e9
    )
}
