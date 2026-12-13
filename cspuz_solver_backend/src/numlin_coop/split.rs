use super::{Lit, Mode, NumlinSearch, Options, Split};
use std::collections::{HashSet, VecDeque};

pub(super) type Path = Vec<Lit>;

pub(super) struct Candidates {
    primary: Vec<Lit>,
    edges: Vec<Lit>,
    limit: usize,
}

impl Candidates {
    pub fn new(solver: &NumlinSearch, split: Split, limit: usize) -> Self {
        let primary = if split == Split::Height {
            solver.cuts().to_vec()
        } else {
            vec![]
        };
        let edges = solver.edges().iter().filter_map(|v| v.ok()).collect();
        Self {
            primary,
            edges,
            limit,
        }
    }

    pub fn pick(&self, solver: &mut NumlinSearch, path: &[Lit]) -> Option<(Lit, Split)> {
        if !self.primary.is_empty() {
            if let Some(p) = solver.pick_split(path, &self.primary, self.limit) {
                return Some((p, Split::Height));
            }
        }
        solver
            .pick_split(path, &self.edges, self.limit)
            .map(|p| (p, Split::Edge))
    }
}

pub(super) struct Partition {
    queue: VecDeque<Path>,
    // Includes both queued and claimed paths.
    pub pending: usize,
    // In validation runs, independently track the leaves not yet discharged.
    live: Option<HashSet<Path>>,
    pub sizes: Vec<u64>,
    pub splits: usize,
    pub height_splits: usize,
}

impl Partition {
    pub fn new(check: bool) -> Self {
        Self {
            queue: VecDeque::new(),
            pending: 1,
            live: check.then(|| HashSet::from([vec![]])),
            sizes: vec![],
            splits: 0,
            height_splits: 0,
        }
    }

    // Both static and dynamic scheduling use this sole partition operation.
    // The caller keeps one side and enqueues its exact complement.
    pub fn divide(&mut self, path: &mut Path, (p, kind): (Lit, Split)) {
        let mut other = path.clone();
        other.push(!p);
        if let Some(live) = &mut self.live {
            assert!(live.remove(path));
            assert!(path.iter().all(|q| p.var() != q.var()));
            assert!(live.insert(other.clone()));
        }
        path.push(p);
        if let Some(live) = &mut self.live {
            assert!(live.insert(path.clone()));
        }
        self.queue.push_back(other);
        self.pending += 1;
        self.splits += 1;
        self.height_splits += usize::from(kind == Split::Height);
    }

    pub fn start(&mut self, solver: &mut NumlinSearch, candidates: &Candidates, target: usize) {
        self.queue.push_back(vec![]);
        let mut fixed = vec![];
        while self.pending < target {
            let Some(mut path) = self.queue.pop_front() else {
                break;
            };
            if let Some(p) = candidates.pick(solver, &path) {
                self.divide(&mut path, p);
                self.queue.push_back(path);
            } else {
                fixed.push(path);
            }
        }
        self.queue.extend(fixed);
    }

    pub fn claim(&mut self) -> Option<Path> {
        self.queue.pop_front()
    }

    // Age counts only conflicts since the last split or claim. Both children
    // have to earn their next split, including the one retained by the donor.
    pub fn can_donate(&mut self, capacity: usize, total: u64, age: u64, opts: &Options) -> bool {
        if self.pending >= capacity {
            return false;
        }
        match opts.mode {
            Mode::Dynamic => return age >= opts.split_after.max(1),
            // Give static splitting a chance on short runs. Once this solver
            // has accumulated enough work across claims, use a shorter delay
            // per child to spread an expensive tail.
            Mode::Adaptive if total >= opts.split_warmup.unwrap_or(262_144) => (),
            _ => return false,
        }
        // Most leaves can be nearly free, so a multiple of the median alone
        // would allow a split at every exchange.
        let minimum = if opts.split_after == 0 {
            16_384
        } else {
            opts.split_after
        };
        if age < minimum {
            return false;
        }
        if self.pending == 1 {
            return true;
        }
        let n = self.sizes.len();
        if n == 0 {
            return false;
        }
        // Only the multiset matters for the final statistics. Compare with
        // four times the median, keeping half-integers for even counts.
        let (left, &mut upper, _) = self.sizes.select_nth_unstable(n / 2);
        let lower = if n % 2 == 0 {
            *left.iter().max().unwrap()
        } else {
            upper
        };
        age >= lower.saturating_add(upper).saturating_mul(2)
    }

    pub fn complete(&mut self, path: Path, conflicts: u64) {
        self.sizes.push(conflicts);
        self.pending -= 1;
        if let Some(live) = &mut self.live {
            assert!(live.remove(&path));
            assert_eq!(live.len(), self.pending);
        }
        if self.pending == 0 {
            assert!(self.queue.is_empty());
            assert_eq!(self.sizes.len(), self.splits + 1);
        }
    }
}
