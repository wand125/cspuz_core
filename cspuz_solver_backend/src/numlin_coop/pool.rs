use super::{Answer, Flow, Lit, NumlinSearch, Share};
use std::collections::{HashMap, HashSet, VecDeque};
use std::sync::Arc;

#[derive(Eq, PartialEq, Hash)]
pub(super) enum Clause {
    Local(Flow, Vec<Lit>),
    // (row-major edge index, required value), independent of SAT numbering.
    Edges(Vec<(usize, bool)>),
}

impl Clause {
    fn translate(&self, flow: Flow, solver: &NumlinSearch) -> Option<Vec<Lit>> {
        match self {
            Self::Local(source, lits) => (*source == flow).then(|| lits.clone()),
            Self::Edges(edges) => {
                let mut lits = vec![];
                for &(i, value) in edges {
                    match solver.edges()[i] {
                        Ok(lit) => lits.push(if value { lit } else { !lit }),
                        Err(v) if v == value => return None, // Already true.
                        Err(_) => (),
                    }
                }
                Some(lits)
            }
        }
    }
}

#[derive(Default)]
pub(super) struct Pool {
    fingerprints: HashMap<Flow, u64>,
    pub answers: Vec<Answer>,
    log: VecDeque<(usize, Arc<Clause>)>,
    first: usize,
    seen: HashSet<Arc<Clause>>,
    pub portable: usize,
}

impl Pool {
    pub fn register(&mut self, flow: Flow, solver: &NumlinSearch) {
        let hash = solver.encoding_fingerprint();
        assert_eq!(
            *self.fingerprints.entry(flow).or_insert(hash),
            hash,
            "different SAT encodings for {flow:?}"
        );
    }

    pub fn shared(&self) -> usize {
        self.first + self.log.len()
    }

    pub fn publish(&mut self, id: usize, batch: &mut Batch) {
        for clause in batch.clauses.drain(..) {
            if self.seen.insert(Arc::clone(&clause)) {
                // Evict old entries so long proofs can still exchange new units.
                // Missing an import is safe. Blockers are never evicted.
                if self.log.len() == 100_000 {
                    let (_, old) = self.log.pop_front().unwrap();
                    self.seen.remove(&old);
                    self.first += 1;
                }
                self.portable += usize::from(matches!(*clause, Clause::Edges(_)));
                self.log.push_back((id, clause));
            }
        }
    }

    pub fn record(&mut self, answer: Answer) {
        if !self.answers.contains(&answer) {
            self.answers.push(answer);
        }
    }
}

pub(super) struct Exchange {
    id: usize,
    flow: Flow,
    policy: Share,
    edges: HashMap<Lit, (usize, bool)>,
    checked: Option<NumlinSearch>,
    clauses: usize,
    answers: usize,
    pub imports: usize,
    pub checks: usize,
}

#[derive(Default)]
pub(super) struct Batch {
    pub answers: Vec<Answer>,
    pub clauses: Vec<Arc<Clause>>,
}

impl Exchange {
    pub fn new(
        id: usize,
        flow: Flow,
        policy: Share,
        map_edges: bool,
        solver: &NumlinSearch,
        checked: Option<NumlinSearch>,
    ) -> Self {
        let mut edges = HashMap::new();
        if map_edges || policy == Share::Edges {
            for (i, &edge) in solver.edges().iter().enumerate() {
                if let Ok(lit) = edge {
                    edges.insert(lit, (i, true));
                    edges.insert(!lit, (i, false));
                }
            }
        }
        if let Some(checker) = &checked {
            assert_eq!(
                checker.encoding_fingerprint(),
                solver.encoding_fingerprint()
            );
        }
        Self {
            id,
            flow,
            policy,
            edges,
            checked,
            clauses: 0,
            answers: 0,
            imports: 0,
            checks: 0,
        }
    }

    fn check(&mut self, lits: &[Lit]) {
        if let Some(checker) = &mut self.checked {
            assert!(
                checker.check_shared_clause(lits),
                "unsound clause {lits:?} in {:?}",
                self.flow
            );
            self.checks += 1;
        }
    }

    pub fn export(&mut self, solver: &mut NumlinSearch, closed: Option<&[Lit]>) -> Batch {
        let mut clauses = vec![];
        let mut exports = solver.drain_exports();
        // Exhaustion under P entails !P relative to the blockers already installed.
        // Keep the entire prefix, including decisions that may be redundant.
        if let Some(path) = closed {
            let lemma: Vec<_> = path.iter().map(|&lit| !lit).collect();
            solver.import(&lemma);
            exports.push(lemma);
        }
        for mut lits in exports {
            let portable: Option<Vec<_>> =
                lits.iter().map(|p| self.edges.get(p).copied()).collect();
            if self.policy == Share::Edges && portable.is_none() {
                continue;
            }
            self.check(&lits);
            let clause = if let Some(mut edges) = portable {
                edges.sort_unstable();
                Clause::Edges(edges)
            } else {
                lits.sort_unstable();
                Clause::Local(self.flow, lits)
            };
            clauses.push(Arc::new(clause));
        }
        Batch {
            answers: vec![],
            clauses,
        }
    }

    // Answers are append-only. A single snapshot includes every blocker that
    // any publisher of the accompanying clauses could have seen.
    pub fn receive(&mut self, pool: &Pool, batch: &mut Batch) {
        batch.answers = pool.answers[self.answers..].to_vec();
        self.answers = pool.answers.len();
        batch.clauses = pool
            .log
            .range(self.clauses.saturating_sub(pool.first)..)
            .filter(|(id, _)| *id != self.id)
            .map(|(_, c)| Arc::clone(c))
            .collect();
        self.clauses = pool.shared();
    }

    pub fn install(&mut self, solver: &mut NumlinSearch, batch: Batch) {
        for answer in batch.answers {
            solver.block(&answer);
            if let Some(checker) = &mut self.checked {
                checker.block(&answer);
            }
        }
        for clause in batch.clauses {
            if !solver.is_feasible() {
                break;
            }
            if let Some(lits) = clause.translate(self.flow, solver) {
                self.check(&lits);
                solver.import(&lits);
                self.imports += 1;
            }
        }
    }
}
