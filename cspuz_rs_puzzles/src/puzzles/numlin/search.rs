//! A persistent, bounded search with a monotonically growing set of answers.
//! Unlike independent cube enumeration, blocking an answer here is permanent.
use super::{build_model, NumlinOptions, NumlinSatLiteral as Lit};
use cspuz_rs::graph::{BoolGridEdges, BoolGridEdgesModel};
use cspuz_rs::solver::Solver;

pub struct NumlinSearch {
    solver: Solver<'static>,
    lines: BoolGridEdges,
    edges: Vec<Result<Lit, bool>>,
    cuts: Vec<Lit>,
    fingerprint: u64,
    feasible: bool,
}

impl NumlinSearch {
    pub fn new(clues: &[Vec<Option<i32>>], options: NumlinOptions) -> Self {
        let mut vars = vec![];
        let (mut solver, lines) = build_model(clues, true, &[], options, Some(&mut vars));
        let feasible = solver.encode();
        let fingerprint = solver.glucose().encoding_fingerprint();
        let mut edges = vec![];
        let mut cuts = vec![];
        if feasible {
            for edge in (&lines.horizontal).into_iter().chain(&lines.vertical) {
                edges.push(solver.encoded_bool_literal(edge));
            }
            // Take the central threshold first at each corner, then its neighbors.
            let mut ranked = vec![];
            for var in &vars {
                if let Some(lits) = solver.order_literals(var) {
                    for (i, &lit) in lits.iter().enumerate() {
                        ranked.push(((2 * i + 1).abs_diff(lits.len()), lit));
                    }
                }
            }
            ranked.sort_by_key(|&(distance, _)| distance);
            cuts.extend(ranked.into_iter().map(|(_, lit)| lit));
        }
        Self {
            solver,
            lines,
            edges,
            cuts,
            fingerprint,
            feasible,
        }
    }

    pub fn encoding_fingerprint(&self) -> u64 {
        self.fingerprint
    }

    /// Indexed by SAT variable number. Only exchange indices between instances
    /// with the same original encoding fingerprint.
    pub fn positive_literals(&mut self) -> Vec<Lit> {
        self.solver
            .glucose()
            .all_vars()
            .into_iter()
            .map(|var| var.as_lit(false))
            .collect()
    }

    pub fn is_feasible(&self) -> bool {
        self.feasible
    }

    /// Horizontal then vertical, both row-major. Err denotes a folded constant.
    pub fn edges(&self) -> &[Result<Lit, bool>] {
        &self.edges
    }

    pub fn cuts(&self) -> &[Lit] {
        &self.cuts
    }

    pub fn pick_split(&mut self, prefix: &[Lit], candidates: &[Lit], limit: usize) -> Option<Lit> {
        if !self.feasible {
            return None;
        }
        self.solver.glucose().pick_split(prefix, candidates, limit)
    }

    /// None means a budget yield. Some(None) proves the current prefix exhausted.
    /// A returned model is not blocked until the caller commits it.
    pub fn step(&mut self, prefix: &[Lit], budget: u64) -> Option<Option<BoolGridEdgesModel>> {
        if !self.feasible {
            return Some(None);
        }
        self.solver
            .glucose()
            .set_conf_budget(budget.try_into().unwrap());
        let result = self
            .solver
            .solve_encoded_with_assumptions_limited(prefix)
            .map(|model| model.map(|m| m.get(&self.lines)));
        self.solver.glucose().budget_off();
        result
    }

    /// Block the entire edge projection, including all auxiliary assignments.
    pub fn block(&mut self, answer: &BoolGridEdgesModel) {
        if !self.feasible {
            return;
        }
        for (grid, shape) in [
            (&answer.horizontal, self.lines.horizontal.shape()),
            (&answer.vertical, self.lines.vertical.shape()),
        ] {
            assert_eq!(grid.len(), shape.0);
            assert!(grid.iter().all(|row| row.len() == shape.1));
        }
        let values = answer.horizontal.iter().chain(&answer.vertical).flatten();
        let mut clause = vec![];
        for (&edge, &value) in self.edges.iter().zip(values) {
            match edge {
                Ok(lit) => clause.push(if value { !lit } else { lit }),
                Err(v) => assert_eq!(v, value),
            }
        }
        self.feasible = self.solver.glucose().add_clause(&clause);
    }

    pub fn conflicts(&mut self) -> u64 {
        self.solver.glucose().stats_conflicts()
    }

    pub fn set_export_limits(&mut self, size: usize, lbd: u32) {
        self.solver.glucose().set_export_limits(size, lbd);
    }

    pub fn drain_exports(&mut self) -> Vec<Vec<Lit>> {
        self.solver.glucose().drain_exports()
    }

    /// Only import clauses entailed by the base encoding plus installed blockers.
    pub fn import(&mut self, clause: &[Lit]) {
        if self.feasible {
            self.feasible = self.solver.glucose().add_learnt(clause);
        }
    }

    /// Use a separate solver with the same blockers and no imports.
    pub fn check_shared_clause(&mut self, clause: &[Lit]) -> bool {
        if !self.feasible {
            return true;
        }
        let negated: Vec<_> = clause.iter().map(|&lit| !lit).collect();
        self.solver
            .glucose()
            .solve_with_assumptions_limited(&negated)
            == Some(false)
    }
}
