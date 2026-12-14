use super::*;
use cspuz_rs_puzzles::puzzles::numlin::enumerate_answers_numlin_with_options;

pub(super) fn gadgets(n: usize) -> Vec<Vec<Option<i32>>> {
    // Independent two-way paths separated by columns of adjacent pairs.
    let mut board = vec![vec![None; n * 6]; 3];
    for i in 0..n {
        let k = 5 * i as i32 + 1;
        board[0][6 * i + 1] = Some(k);
        board[1][6 * i] = Some(k);
        board[1][6 * i + 1..6 * i + 3].fill(Some(k + 1));
        for y in 0..3 {
            board[y][6 * i + 4..6 * i + 6].fill(Some(k + 2 + y as i32));
        }
    }
    board
}

fn sorted(answers: Vec<Answer>) -> Vec<Vec<bool>> {
    let mut keys: Vec<Vec<_>> = answers
        .into_iter()
        .map(|a| {
            a.horizontal
                .into_iter()
                .chain(a.vertical)
                .flatten()
                .collect()
        })
        .collect();
    keys.sort();
    keys
}

fn reference(board: &[Vec<Option<i32>>], model: NumlinOptions) -> Vec<Vec<bool>> {
    sorted(enumerate_answers_numlin_with_options(
        board,
        1000,
        &[],
        NumlinOptions {
            flow: Flow::Off,
            ..model
        },
    ))
}

#[test]
fn complete_edge_sets() {
    let row = vec![Some(1), None, None, Some(1)];
    let column = row.iter().map(|&c| vec![c]).collect();
    let boards = [
        gadgets(1),
        gadgets(4),
        vec![row],
        column,
        vec![vec![None; 3]; 3],
        vec![vec![Some(1), None], vec![None, None]],
        vec![vec![Some(1), Some(1)], vec![Some(1), None]],
        vec![vec![Some(1), Some(1)], vec![Some(1), Some(1)]],
        vec![
            vec![None, Some(1), None, None, None],
            vec![None, None, None, Some(2), None],
            vec![None, None, None, None, None],
            vec![Some(1), None, None, None, Some(2)],
        ],
    ];
    let mut checks = 0;
    let mut splits = 0;
    let mut donations = 0;
    let mut adaptive_donations = 0;
    for (idx, board) in boards.iter().enumerate() {
        let expected = reference(board, NumlinOptions::default());
        if idx == 0 {
            assert_eq!(expected.len(), 2);
        }
        if idx == 1 {
            assert!(expected.len() >= 16);
        }
        for (mode, share, flows, split) in [
            (
                Mode::Race,
                Share::None,
                vec![Flow::On, Flow::Left],
                Split::Edge,
            ),
            (Mode::Portfolio, Share::All, vec![Flow::On], Split::Edge),
            (
                Mode::Portfolio,
                Share::Edges,
                vec![Flow::Left, Flow::Right],
                Split::Edge,
            ),
            (
                Mode::Portfolio,
                Share::All,
                vec![Flow::On, Flow::Diagonal],
                Split::Edge,
            ),
            (Mode::Static, Share::All, vec![Flow::On], Split::Height),
            (Mode::Static, Share::None, vec![Flow::On], Split::Edge),
            (
                Mode::Dynamic,
                Share::All,
                vec![Flow::Diagonal],
                Split::Height,
            ),
            (Mode::Dynamic, Share::Edges, vec![Flow::On], Split::Edge),
            (Mode::Adaptive, Share::All, vec![Flow::On], Split::Height),
        ] {
            let opts = Options {
                mode,
                share,
                flows,
                split,
                threads: 3,
                check: true,
                max: 1000,
                interval: 1,
                cubes: usize::from(mode == Mode::Adaptive),
                split_after: u64::from(mode == Mode::Adaptive),
                split_warmup: (mode == Mode::Adaptive).then_some(0),
                size: 64,
                lbd: 0,
                ..Options::default()
            };
            let (state, stats) = solve(board, &opts);
            check_answers(board, opts.model, &state.pool.answers, true);
            checks += stats.checks;
            if opts.partitioned() {
                assert_eq!(state.work.pending, 0);
                assert_eq!(state.work.sizes.iter().sum::<u64>(), stats.conflicts);
                splits += state.work.splits;
                if mode == Mode::Dynamic {
                    donations += state.work.splits;
                } else if mode == Mode::Adaptive {
                    adaptive_donations += state.work.splits;
                }
            }
            assert_eq!(sorted(state.pool.answers), expected, "board {idx}");
        }
    }
    assert!(checks > 0);
    assert!(splits > 0);
    assert!(donations > 0);
    assert!(adaptive_donations > 0);

    for mode in [Mode::Static, Mode::Dynamic, Mode::Adaptive] {
        for whole in [false, true] {
            for board in &boards {
                let opts = Options {
                    mode,
                    whole,
                    share_closed: true,
                    cubes: if whole { 4 } else { 0 },
                    split_after: if mode == Mode::Static { 0 } else { 1 },
                    split_warmup: (mode == Mode::Adaptive).then_some(0),
                    check: true,
                    threads: 3,
                    interval: 1,
                    max: 1000,
                    ..Options::default()
                };
                let (state, _) = solve(board, &opts);
                assert_eq!(sorted(state.pool.answers), reference(board, opts.model));
            }
        }
    }
    // Limits and configurations in which no height literal may be present.
    for model in [
        NumlinOptions {
            edges_only: true,
            ..Default::default()
        },
        NumlinOptions {
            log_encoding: true,
            ..Default::default()
        },
        NumlinOptions {
            full_cover: true,
            ..Default::default()
        },
        NumlinOptions {
            rules: "diag,wedge,g2".parse().unwrap(),
            ..Default::default()
        },
        NumlinOptions {
            short_only: true,
            ..Default::default()
        },
    ] {
        let opts = Options {
            model,
            mode: Mode::Static,
            max: if model.short_only { 1 } else { 2 },
            check: true,
            threads: 2,
            ..Options::default()
        };
        let (state, _) = solve(&boards[1], &opts);
        let keys = sorted(state.pool.answers);
        let valid = reference(
            &boards[1],
            NumlinOptions {
                short_only: false,
                ..model
            },
        );
        if model.short_only {
            assert_eq!(keys.len(), reference(&boards[1], model).len());
        } else {
            assert_eq!(keys.len(), opts.max.min(valid.len()));
        }
        assert!(keys.iter().all(|key| valid.contains(key)));
        assert!(keys.windows(2).all(|pair| pair[0] != pair[1]));
    }
}

#[test]
fn adaptive_matches_unsplit_search_across_rule_sets() {
    for rules in ["off", "wedge", "diag,wedge,g2"] {
        for edges_only in [false, true] {
            let model = NumlinOptions {
                rules: rules.parse().unwrap(),
                edges_only,
                ..Default::default()
            };
            for board in [gadgets(3), vec![vec![Some(1), None, Some(1)]]] {
                let expected = reference(&board, model);
                for threads in [1, 3] {
                    let opts = Options {
                        model,
                        mode: Mode::Adaptive,
                        threads,
                        check: true,
                        max: 1000,
                        ..Options::default()
                    };
                    let (state, stats) = solve(&board, &opts);
                    assert_eq!(state.work.pending, 0);
                    if threads == 1 {
                        assert_eq!(state.work.splits, 0);
                    }
                    assert_eq!(state.work.sizes.iter().sum::<u64>(), stats.conflicts);
                    assert_eq!(sorted(state.pool.answers), expected);
                }
            }
        }
    }
}

#[test]
fn adaptive_splits_only_old_outliers_or_the_last_cube() {
    let opts = Options {
        mode: Mode::Adaptive,
        ..Options::default()
    };
    let mut work = Partition::new(false);
    work.pending = 2;
    assert!(!work.can_donate(4, 262_144, 100_000, &opts));
    work.sizes = vec![32_000, 1, 20_000, 20_001];
    assert!(!work.can_donate(2, 262_144, 100_000, &opts));
    assert!(!work.can_donate(4, 262_143, 100_000, &opts));
    assert!(!work.can_donate(4, 262_144, 80_001, &opts));
    assert!(work.can_donate(4, 262_144, 80_002, &opts));
    work.sizes.push(1);
    assert!(work.can_donate(4, 262_144, 80_000, &opts));
    assert!(!work.can_donate(4, 262_144, 65_536, &opts));
    work.pending = 1;
    assert!(!work.can_donate(4, 262_144, 16_383, &opts));
    assert!(work.can_donate(4, 262_144, 16_384, &opts));
    work.sizes = vec![0, 0, 0];
    work.pending = 2;
    assert!(!work.can_donate(4, 262_144, 1, &opts));
    let quick = Options {
        split_after: 1,
        split_warmup: Some(0),
        ..opts
    };
    assert!(work.can_donate(4, 1, 1, &quick));
}

#[test]
fn library_returns_the_first_grid_and_complete_partition() {
    let board = gadgets(1);
    let url = cspuz_rs_puzzles::puzzles::numlin::serialize_problem(&board).unwrap();
    let result = run([
        "--quiet",
        "--check-answers",
        "--mode",
        "static",
        "--max",
        "3",
        &url,
    ]
    .into_iter()
    .map(String::from));
    assert_eq!(result.code, 0);
    assert_eq!(result.solutions, 2);
    assert_eq!(result.cubes_solved, result.cubes);
    let expected = reference(&board, NumlinOptions::default());
    assert!(expected.contains(&sorted(vec![result.first.unwrap()])[0]));
}

#[test]
fn blockers_precede_dependent_exports() {
    let board = gadgets(1);
    let make = |flow| {
        NumlinSearch::new(
            &board,
            NumlinOptions {
                flow,
                ..Default::default()
            },
        )
    };
    let mut a = make(Flow::On);
    let mut b = make(Flow::Diagonal);
    let mut sender = Exchange::new(0, Flow::On, Share::Edges, true, &a, Some(make(Flow::On)));
    let mut receiver = Exchange::new(
        1,
        Flow::Diagonal,
        Share::Edges,
        true,
        &b,
        Some(make(Flow::Diagonal)),
    );
    let mut pool = Pool::default();
    let first = a.step(&[], 10_000).unwrap().unwrap();
    let values = first.horizontal.iter().chain(&first.vertical).flatten();
    let mut batch = sender.export(&mut a, None);
    pool.record(first.clone());
    sender.receive(&pool, &mut batch);
    sender.install(&mut a, batch);
    // Find a one-edge prefix that became impossible only with the blocker.
    let mut unblocked = make(Flow::On);
    let p = a
        .edges()
        .iter()
        .zip(values)
        .filter_map(|(&lit, &v)| lit.ok().map(|l| if v { l } else { !l }))
        .collect::<Vec<_>>()
        .into_iter()
        .find(|&p| a.step(&[p], 10_000) == Some(None))
        .unwrap();
    assert!(!unblocked.check_shared_clause(&[!p]));
    let mut batch = sender.export(&mut a, Some(&[p]));
    pool.publish(0, &mut batch);
    assert_eq!(pool.portable, 1);
    receiver.receive(&pool, &mut batch);
    receiver.install(&mut b, batch);
    assert_eq!(receiver.checks, 1);
    let second = b.step(&[], 10_000).unwrap().unwrap();
    assert_ne!(first, second);
    assert_eq!(
        sorted(vec![first, second]),
        reference(&board, NumlinOptions::default())
    );
}

#[test]
fn each_split_covers_both_sides() {
    let board = gadgets(3);
    let opts = NumlinOptions {
        flow: Flow::On,
        ..NumlinOptions::default()
    };
    let source = NumlinSearch::new(&board, opts);
    let edge = source.edges().iter().find_map(|&l| l.ok()).unwrap();
    assert!(!source.cuts().is_empty());
    for (p, kind) in [(edge, Split::Edge), (source.cuts()[0], Split::Height)] {
        let mut work = Partition::new(true);
        let mut path = vec![];
        work.divide(&mut path, (p, kind));
        let other = work.claim().unwrap();
        assert_eq!(path, vec![p]);
        assert_eq!(other, vec![!p]);
        let mut all = Pool::default();
        for prefix in [path, other] {
            let mut solver = NumlinSearch::new(&board, opts);
            assert_eq!(source.encoding_fingerprint(), solver.encoding_fingerprint());
            loop {
                match solver.step(&prefix, 10) {
                    Some(Some(answer)) => {
                        solver.block(&answer);
                        all.record(answer);
                    }
                    Some(None) => break,
                    None => (),
                }
            }
            work.complete(prefix, solver.conflicts());
        }
        assert_eq!(work.pending, 0);
        assert_eq!(sorted(all.answers), reference(&board, opts));
    }
}
