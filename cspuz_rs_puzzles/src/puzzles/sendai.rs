use std::ops::Index;

use crate::util::Grid;
use cspuz_rs::graph;
use cspuz_rs::serializer::{
    problem_to_url_with_context_pzprxs, url_to_problem, Choice, Combinator, Context, Dict, HexInt,
    Optionalize, RoomsWithValues, Size, Spaces,
};
use cspuz_rs::solver::{any, count_true, sum, BoolExpr, Solver, FALSE};

use cspuz_core::custom_constraints::SimpleCustomConstraint;

pub static STAT: [std::sync::atomic::AtomicU64; 10] = [
    std::sync::atomic::AtomicU64::new(0),
    std::sync::atomic::AtomicU64::new(0),
    std::sync::atomic::AtomicU64::new(0),
    std::sync::atomic::AtomicU64::new(0),
    std::sync::atomic::AtomicU64::new(0),
    std::sync::atomic::AtomicU64::new(0),
    std::sync::atomic::AtomicU64::new(0),
    std::sync::atomic::AtomicU64::new(0),
    std::sync::atomic::AtomicU64::new(0),
    std::sync::atomic::AtomicU64::new(0),
];
/// Sizes of the closed units that had no twin (1, 2, 3, 4, 5-8, 9-16, 17-32, 33+).
pub static CLOSED_HIST: [std::sync::atomic::AtomicU64; 8] = [
    std::sync::atomic::AtomicU64::new(0),
    std::sync::atomic::AtomicU64::new(0),
    std::sync::atomic::AtomicU64::new(0),
    std::sync::atomic::AtomicU64::new(0),
    std::sync::atomic::AtomicU64::new(0),
    std::sync::atomic::AtomicU64::new(0),
    std::sync::atomic::AtomicU64::new(0),
    std::sync::atomic::AtomicU64::new(0),
];
fn stat(i: usize) {
    STAT[i].fetch_add(1, std::sync::atomic::Ordering::Relaxed);
}
thread_local! {
    static BUILD_START: std::time::Instant = std::time::Instant::now();
    /// The switches of the model being built on this thread (see [`SendaiModel`]).
    static OPTIONS: std::cell::RefCell<String> = const { std::cell::RefCell::new(String::new()) };
}
thread_local! {
    /// (prefectures the "prep" step finished, candidates it found, those with 3 or more cities) since the thread started, for tests
    static PREP_STAT: std::cell::Cell<(usize, usize, usize)> =
        const { std::cell::Cell::new((0, 0, 0)) };
}
fn has_opt(name: &str) -> bool {
    OPTIONS.with(|o| o.borrow().split(',').any(|s| s == name))
}

/// The model handed to the SAT solver.  Every model accepts exactly the same answers; they differ
/// only in the redundant constraints, and so in speed.  No single model is the fastest on every
/// board, so a caller with spare threads (or Web Workers) can start several and take the first result.
///
/// The switches (comma separated, also accepted from the environment variable `SENDAI_OPT`, which
/// overrides the model, for experiments):
///
/// - `noverify`: do not re-check every explanation of the lazy constraints.
/// - `forest`, `cut`: stronger explanations in the city-count constraint.
/// - `witness`, `closed`, `lite`: the shape constraint.  `closed` requires a finished city to have an
///   identical city touching it, `lite` skips the scan of unfinished cities (needs `closed`).
///   `incr` (needs `closed` and `lite`) re-checks only the cities whose borders changed since the
///   last successful check; it reports the same conflicts in the same order, so the search is the
///   same.  `incrcheck` compares it with the full check on every call, `slowcheck` turns the
///   shortcuts of `lite` off.
/// - `euler`, `eulerhi`, `tj`, `tjx`: counting of branch points of the borders per prefecture.
/// - `twin`: one variable per cell and translation, "this cell's city, moved by t, is a city too".
///   `tprune` drops translations that cannot fit, `share` uses one variable for both ends.
/// - `area`: upper bounds of the city sizes.
/// - `city`, `size`, `pair`: for small prefectures with a number, cities as explicit numbered sets,
///   with their sizes and partners.
/// - `prep`: before the search, in a prefecture too large for cities with a twin outside, list every
///   way to divide the small prefectures enclosed in it and to place their twins; when that leaves
///   exactly two cities, they are S and S + t, found without search.  The borders common to all the
///   candidates are fixed.  Nothing is concluded when the list cannot be completed.
/// - Not used by any model, kept for experiments (they did not pay off in general): `ctouch`,
///   `poly`, `treereason`, `twin4`, `tcount`, `tline`, `tpref`.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Default)]
pub enum SendaiModel {
    /// The model of upstream cspuz: two lazy constraints only.
    Original,
    /// Redundant constraints on cells and borders.  The fastest on most boards.
    #[default]
    Cell,
    /// `Cell` plus explicit numbered cities in small prefectures.  Slower on most boards, but it
    /// solves boards with a few large cities that `Cell` cannot.
    City,
}

impl SendaiModel {
    fn options(self) -> &'static str {
        match self {
            SendaiModel::Original => "",
            SendaiModel::Cell => {
                "noverify,forest,cut,witness,twin,closed,tj,tjx,lite,tprune,share,area,incr,prep"
            }
            SendaiModel::City => {
                "noverify,euler,eulerhi,forest,cut,witness,twin,closed,tj,tjx,area,city,size,pair,prep"
            }
        }
    }
}

#[derive(Clone, Copy, Debug, Default)]
pub struct SendaiConfig {
    pub model: SendaiModel,
    /// A random seed for the SAT solver, with random initial activities.  The time of the hard
    /// boards depends on luck, so different seeds are worth running side by side.
    pub seed: Option<f64>,
}

impl SendaiConfig {
    /// The variants of a portfolio: even = the cell model, odd = the city model; from 2 on, with a
    /// random seed.  Variant 0 is the default.
    pub fn from_variant(variant: usize) -> SendaiConfig {
        SendaiConfig {
            model: if variant % 2 == 0 {
                SendaiModel::Cell
            } else {
                SendaiModel::City
            },
            seed: if variant < 2 {
                None
            } else {
                Some((variant / 2) as f64)
            },
        }
    }
}

/// The result of [`prep_translated_pair`]: every way to divide a prefecture and the small prefectures
/// enclosed in it that passes the necessary conditions looked at.
struct PairPrep {
    /// per candidate: the city of every cell (-1 outside the prefectures looked at)
    candidates: Vec<Vec<i32>>,
    leaves: usize,
}

/// A city as its cells (y, x), sorted.
type PrepCity = Vec<(i32, i32)>;

/// All the ways to divide `cells` into exactly `c` connected cities (`None` if there are too many).
fn prep_room_partitions(
    cells: &[(usize, usize)],
    c: usize,
    limit: usize,
) -> Option<Vec<Vec<PrepCity>>> {
    let n = cells.len();
    let mut nb = vec![vec![]; n];
    for i in 0..n {
        for j in 0..n {
            if cells[i].0.abs_diff(cells[j].0) + cells[i].1.abs_diff(cells[j].1) == 1 {
                nb[i].push(j);
            }
        }
    }
    let mut res = vec![];
    let mut label = vec![0usize; n];
    let mut visited = 0usize;
    // restricted growth strings: label[i] <= 1 + max(label[..i])
    #[allow(clippy::too_many_arguments)]
    fn rec(
        i: usize,
        used: usize,
        c: usize,
        label: &mut Vec<usize>,
        nb: &[Vec<usize>],
        cells: &[(usize, usize)],
        res: &mut Vec<Vec<PrepCity>>,
        visited: &mut usize,
        limit: usize,
    ) -> bool {
        let n = cells.len();
        *visited += 1;
        if *visited > limit {
            return false;
        }
        if i == n {
            if used != c {
                return true;
            }
            let mut seen = vec![false; n];
            for s in 0..n {
                if seen[s] {
                    continue;
                }
                // the first cell of a label must reach every cell of the label
                let mut stack = vec![s];
                seen[s] = true;
                while let Some(v) = stack.pop() {
                    for &u in &nb[v] {
                        if !seen[u] && label[u] == label[s] {
                            seen[u] = true;
                            stack.push(u);
                        }
                    }
                }
                if (0..n).any(|v| label[v] == label[s] && !seen[v]) {
                    return true;
                }
            }
            let mut cities = vec![vec![]; c];
            for v in 0..n {
                cities[label[v]].push((cells[v].0 as i32, cells[v].1 as i32));
            }
            for city in cities.iter_mut() {
                city.sort();
            }
            res.push(cities);
            return true;
        }
        if used + (n - i) < c {
            return true;
        }
        for l in 0..=used.min(c - 1) {
            label[i] = l;
            if !rec(
                i + 1,
                used.max(l + 1),
                c,
                label,
                nb,
                cells,
                res,
                visited,
                limit,
            ) {
                return false;
            }
        }
        true
    }
    if rec(
        0,
        0,
        c,
        &mut label,
        &nb,
        cells,
        &mut res,
        &mut visited,
        limit,
    ) {
        Some(res)
    } else {
        None
    }
}

/// `b` is `a` moved by a translation, and they share an edge (both sorted).
fn prep_adjacent_translate(a: &[(i32, i32)], b: &[(i32, i32)]) -> bool {
    if a.len() != b.len() {
        return false;
    }
    let t = (b[0].0 - a[0].0, b[0].1 - a[0].1);
    if !a.iter().zip(b).all(|(p, q)| (p.0 + t.0, p.1 + t.1) == *q) {
        return false;
    }
    a.iter().any(|&(y, x)| {
        [(1, 0), (-1, 0), (0, 1), (0, -1)]
            .iter()
            .any(|&(dy, dx)| b.binary_search(&(y + dy, x + dx)).is_ok())
    })
}

struct PrepCtx<'a> {
    h: usize,
    w: usize,
    p: usize,
    k: usize,
    room_of: &'a [Vec<usize>],
    p_cells: &'a [(usize, usize)],
    /// per enclosed prefecture: its divisions, as (cities, the cities without a twin inside it)
    enclosed: Vec<Vec<(Vec<PrepCity>, Vec<usize>)>>,
    placements: std::collections::BTreeMap<PrepCity, Vec<Vec<usize>>>,
    chosen: Vec<usize>,
    d: Vec<Vec<usize>>,
    occ: Vec<bool>,
    leaves: usize,
    leaf_limit: usize,
    aborted: bool,
    candidates: Vec<Vec<i32>>,
}

impl PrepCtx<'_> {
    /// The copies of `city` inside the prefecture p that share an edge with it.
    fn placements_of(&mut self, city: &[(i32, i32)]) -> Vec<Vec<usize>> {
        if let Some(v) = self.placements.get(city) {
            return v.clone();
        }
        let (hi, wi) = (self.h as i32, self.w as i32);
        let mut res = vec![];
        for ty in (1 - hi)..hi {
            for tx in (1 - wi)..wi {
                if (ty, tx) == (0, 0) {
                    continue;
                }
                let inside = city.iter().all(|&(y, x)| {
                    let (y2, x2) = (y + ty, x + tx);
                    0 <= y2
                        && y2 < hi
                        && 0 <= x2
                        && x2 < wi
                        && self.room_of[y2 as usize][x2 as usize] == self.p
                });
                if !inside {
                    continue;
                }
                let moved: Vec<(i32, i32)> = city.iter().map(|&(y, x)| (y + ty, x + tx)).collect();
                if prep_adjacent_translate(city, &moved) {
                    res.push(
                        moved
                            .iter()
                            .map(|&(y, x)| y as usize * self.w + x as usize)
                            .collect(),
                    );
                }
            }
        }
        self.placements.insert(city.to_vec(), res.clone());
        res
    }

    fn rec_room(&mut self, ri: usize) {
        if self.aborted {
            return;
        }
        if ri == self.enclosed.len() {
            self.leaf();
            return;
        }
        for pi in 0..self.enclosed[ri].len() {
            self.chosen.push(pi);
            self.rec_city(ri, pi, 0);
            self.chosen.pop();
            if self.aborted {
                return;
            }
        }
    }

    fn rec_city(&mut self, ri: usize, pi: usize, ni: usize) {
        if self.aborted {
            return;
        }
        if ni == self.enclosed[ri][pi].1.len() {
            self.rec_room(ri + 1);
            return;
        }
        let city = self.enclosed[ri][pi].0[self.enclosed[ri][pi].1[ni]].clone();
        for pl in self.placements_of(&city) {
            if self.d.contains(&pl) {
                // two cities sharing one twin
                self.rec_city(ri, pi, ni + 1);
            } else if self.d.len() + 2 < self.k && pl.iter().all(|&c| !self.occ[c]) {
                for &c in &pl {
                    self.occ[c] = true;
                }
                self.d.push(pl.clone());
                self.rec_city(ri, pi, ni + 1);
                self.d.pop();
                for &c in &pl {
                    self.occ[c] = false;
                }
            }
            if self.aborted {
                return;
            }
        }
    }

    fn leaf(&mut self) {
        self.leaves += 1;
        if self.leaves > self.leaf_limit || self.d.len() + 2 < self.k {
            // too many, or three or more cities are left: this method cannot finish the prefecture
            self.aborted = true;
            return;
        }
        let (h, w) = (self.h, self.w);
        let (hi, wi) = (h as i32, w as i32);
        let mut rest = vec![false; h * w];
        let mut rest_cells = vec![];
        for &(y, x) in self.p_cells {
            if !self.occ[y * w + x] {
                rest[y * w + x] = true;
                rest_cells.push((y as i32, x as i32));
            }
        }
        let at = |v: &Vec<bool>, y: i32, x: i32| {
            0 <= y && y < hi && 0 <= x && x < wi && v[y as usize * w + x as usize]
        };
        for ty in 0..hi {
            for tx in (1 - wi)..wi {
                if ty == 0 && tx <= 0 {
                    continue;
                }
                // every cell needs the cell before or after it on its line
                if rest_cells
                    .iter()
                    .any(|&(y, x)| !at(&rest, y + ty, x + tx) && !at(&rest, y - ty, x - tx))
                {
                    continue;
                }
                // on every line {c + m t} the cells go S, S + t, S, S + t, ...
                let mut in_s = vec![false; h * w];
                let mut ok = true;
                'lines: for &(y, x) in &rest_cells {
                    if at(&rest, y - ty, x - tx) {
                        continue;
                    }
                    let (mut cy, mut cx) = (y, x);
                    let mut len = 0;
                    while at(&rest, cy, cx) {
                        if len % 2 == 0 {
                            in_s[cy as usize * w + cx as usize] = true;
                        }
                        len += 1;
                        cy += ty;
                        cx += tx;
                    }
                    if len % 2 == 1 {
                        ok = false;
                        break 'lines;
                    }
                }
                if !ok {
                    continue;
                }
                let s_cells: Vec<(i32, i32)> = rest_cells
                    .iter()
                    .cloned()
                    .filter(|&(y, x)| in_s[y as usize * w + x as usize])
                    .collect();
                // S is connected and touches S + t
                let mut seen = vec![false; h * w];
                let mut stack = vec![s_cells[0]];
                seen[s_cells[0].0 as usize * w + s_cells[0].1 as usize] = true;
                let mut cnt = 0;
                let mut touch = false;
                while let Some((y, x)) = stack.pop() {
                    cnt += 1;
                    for (dy, dx) in [(1, 0), (-1, 0), (0, 1), (0, -1)] {
                        let (y2, x2) = (y + dy, x + dx);
                        if at(&in_s, y2, x2) {
                            if !seen[y2 as usize * w + x2 as usize] {
                                seen[y2 as usize * w + x2 as usize] = true;
                                stack.push((y2, x2));
                            }
                        } else if at(&rest, y2, x2) {
                            touch = true;
                        }
                    }
                }
                if cnt != s_cells.len() || !touch {
                    continue;
                }
                let mut ids = vec![-1i32; h * w];
                let mut next = 0;
                for (ri, &pi) in self.chosen.iter().enumerate() {
                    for city in &self.enclosed[ri][pi].0 {
                        for &(y, x) in city {
                            ids[y as usize * w + x as usize] = next;
                        }
                        next += 1;
                    }
                }
                for pl in &self.d {
                    for &c in pl {
                        ids[c] = next;
                    }
                    next += 1;
                }
                for &(y, x) in &rest_cells {
                    let c = y as usize * w + x as usize;
                    ids[c] = if in_s[c] { next } else { next + 1 };
                }
                self.candidates.push(ids);
            }
        }
    }
}

/// "prep" (Astra): a prefecture p with k cities that is too large for cities with a twin outside
/// (n > k * the largest city around it) holds at least two cities larger than any city around it,
/// twins of each other or of a third one.  A small prefecture enclosed in p needs twins in p for its
/// cities without a twin inside it, and those are small cities of p.  When every way to divide the
/// enclosed prefectures uses up k - 2 cities of p, the rest of p is exactly two cities S and S + t,
/// and for each t there is at most one such S (walk along the lines {c + m t}).
/// Returns every division of p and the enclosed prefectures found this way, or `None` when the
/// method does not apply or was cut off (then nothing may be concluded).
#[allow(clippy::too_many_arguments)]
fn prep_translated_pair(
    h: usize,
    w: usize,
    rooms: &[Vec<(usize, usize)>],
    room_of: &[Vec<usize>],
    clues: &[Option<i32>],
    adj: &[std::collections::BTreeSet<usize>],
    max_size: &[i32],
    p: usize,
) -> Option<PairPrep> {
    let k = match clues[p] {
        Some(c) if c >= 2 => c as usize,
        _ => return None,
    };
    let n = rooms[p].len();
    let u = adj[p].iter().map(|&q| max_size[q]).max().unwrap_or(0) as usize;
    if n <= k * u {
        return None;
    }
    let mut enclosed = vec![];
    for &q in &adj[p] {
        let c = match clues[q] {
            Some(c) if c >= 1 && c as usize <= rooms[q].len() => c as usize,
            _ => continue,
        };
        if adj[q].len() != 1 || rooms[q].len() > 12 {
            continue;
        }
        let parts = match prep_room_partitions(&rooms[q], c, 3_000_000) {
            Some(parts) => parts,
            None => continue,
        };
        let parts = parts
            .into_iter()
            .map(|cities| {
                let need = (0..cities.len())
                    .filter(|&i| {
                        !(0..cities.len())
                            .any(|j| j != i && prep_adjacent_translate(&cities[i], &cities[j]))
                    })
                    .collect::<Vec<_>>();
                (cities, need)
            })
            .collect::<Vec<_>>();
        enclosed.push(parts);
    }
    let mut ctx = PrepCtx {
        h,
        w,
        p,
        k,
        room_of,
        p_cells: &rooms[p],
        enclosed,
        placements: std::collections::BTreeMap::new(),
        chosen: vec![],
        d: vec![],
        occ: vec![false; h * w],
        leaves: 0,
        leaf_limit: 200_000,
        aborted: false,
        candidates: vec![],
    };
    ctx.rec_room(0);
    if ctx.aborted {
        return None;
    }
    Some(PairPrep {
        candidates: ctx.candidates,
        leaves: ctx.leaves,
    })
}

/// For each translation t and cell c: an upper bound of the size of a city containing c whose twin is the city
/// moved by t (0 if there is no such city).  The city lies in A = {c in its room : c + t in one room Q}, is
/// connected there, and has at most one cell on each line {c + m t}; and the part of A around c must touch
/// its own copy moved by t.
fn translation_line_cap(
    h: usize,
    w: usize,
    room_of: &[Vec<usize>],
    no_touch: bool,
) -> std::collections::BTreeMap<(i32, i32), Vec<Vec<i32>>> {
    let mut line_cap = std::collections::BTreeMap::new();
    let hi = h as i32;
    let wi = w as i32;
    let inb = |y: i32, x: i32| 0 <= y && y < hi && 0 <= x && x < wi;
    for ty in (1 - hi)..hi {
        for tx in (1 - wi)..wi {
            if (ty, tx) == (0, 0) {
                continue;
            }
            let mut cap = vec![vec![0i32; w]; h];
            let mut seen = vec![vec![false; w]; h];
            for y in 0..h {
                for x in 0..w {
                    if seen[y][x] || !inb(y as i32 + ty, x as i32 + tx) {
                        continue;
                    }
                    let r = room_of[y][x];
                    let q = room_of[(y as i32 + ty) as usize][(x as i32 + tx) as usize];
                    let mut comp = vec![(y, x)];
                    seen[y][x] = true;
                    let mut k = 0;
                    while k < comp.len() {
                        let (cy, cx) = comp[k];
                        k += 1;
                        for (dy, dx) in [(1i32, 0i32), (-1, 0), (0, 1), (0, -1)] {
                            let (ny, nx) = (cy as i32 + dy, cx as i32 + dx);
                            if !inb(ny, nx) || !inb(ny + ty, nx + tx) {
                                continue;
                            }
                            let (nyu, nxu) = (ny as usize, nx as usize);
                            if seen[nyu][nxu]
                                || room_of[nyu][nxu] != r
                                || room_of[(ny + ty) as usize][(nx + tx) as usize] != q
                            {
                                continue;
                            }
                            seen[nyu][nxu] = true;
                            comp.push((nyu, nxu));
                        }
                    }
                    let mut reps = std::collections::BTreeSet::new();
                    for &(cy, cx) in &comp {
                        let (mut ry, mut rx) = (cy as i32, cx as i32);
                        while inb(ry - ty, rx - tx) {
                            ry -= ty;
                            rx -= tx;
                        }
                        reps.insert((ry, rx));
                    }
                    // S is in comp and S + t is in comp + t: they can touch only if comp and comp + t do
                    let in_comp: std::collections::BTreeSet<(i32, i32)> = comp
                        .iter()
                        .map(|&(cy, cx)| (cy as i32, cx as i32))
                        .collect();
                    let touches = comp.iter().any(|&(cy, cx)| {
                        [(1i32, 0i32), (-1, 0), (0, 1), (0, -1)]
                            .iter()
                            .any(|&(dy, dx)| {
                                in_comp.contains(&(cy as i32 + dy - ty, cx as i32 + dx - tx))
                            })
                    });
                    let value = if touches || no_touch {
                        reps.len() as i32
                    } else {
                        0
                    };
                    for &(cy, cx) in &comp {
                        cap[cy][cx] = value;
                    }
                }
            }
            line_cap.insert((ty, tx), cap);
        }
    }
    line_cap
}

pub fn solve_sendai(
    borders: &graph::InnerGridEdges<Vec<Vec<bool>>>,
    clues: &[Option<i32>],
) -> Option<graph::BoolInnerGridEdgesIrrefutableFacts> {
    solve_sendai_with_config(borders, clues, SendaiConfig::default())
}

pub fn solve_sendai_with_config(
    borders: &graph::InnerGridEdges<Vec<Vec<bool>>>,
    clues: &[Option<i32>],
    config: SendaiConfig,
) -> Option<graph::BoolInnerGridEdgesIrrefutableFacts> {
    let options =
        std::env::var("SENDAI_OPT").unwrap_or_else(|_| config.model.options().to_string());
    solve_sendai_with_options(borders, clues, &options, config.seed)
}

/// Solves with the given switches (see [`SendaiModel`]).
fn solve_sendai_with_options(
    borders: &graph::InnerGridEdges<Vec<Vec<bool>>>,
    clues: &[Option<i32>],
    options: &str,
    seed: Option<f64>,
) -> Option<graph::BoolInnerGridEdgesIrrefutableFacts> {
    let (h, w) = borders.base_shape();
    BUILD_START.with(|_| ());
    OPTIONS.with(|o| *o.borrow_mut() = options.to_string());
    let seed = std::env::var("SENDAI_SEED")
        .ok()
        .and_then(|v| v.parse::<f64>().ok())
        .or(seed);

    let mut solver = match seed {
        Some(seed) => Solver::with_config(cspuz_rs::solver::Config {
            use_log_encoding: false,
            glucose_random_seed: Some(seed),
            glucose_rnd_init_act: true,
            ..cspuz_rs::solver::Config::default()
        }),
        None => Solver::new(),
    };
    let is_border = graph::BoolInnerGridEdges::new(&mut solver, (h, w));
    solver.add_answer_key_bool(&is_border.horizontal);
    solver.add_answer_key_bool(&is_border.vertical);

    for y in 0..h {
        for x in 0..w {
            if y < h - 1 && borders.horizontal[y][x] {
                solver.add_expr(is_border.horizontal.at((y, x)));
            }
            if x < w - 1 && borders.vertical[y][x] {
                solver.add_expr(is_border.vertical.at((y, x)));
            }
        }
    }

    let edges_flat = is_border
        .vertical
        .clone()
        .into_iter()
        .chain(is_border.horizontal.clone())
        .collect::<Vec<_>>();

    /*
    #[cfg(not(test))]
    {
        let constraint = SendaiShapeConstraint::new(h, w);
        solver.add_custom_constraint(Box::new(constraint), edges_flat);
    }
    */

    // #[cfg(test)]
    {
        let constraint = SendaiShapeConstraint::new(h, w);
        let cloned_constraint = SendaiShapeConstraint::new(h, w);

        // TODO: ReasonVerifier is enabled in production as well to catch bugs
        if has_opt("noverify") {
            solver.add_custom_constraint(Box::new(constraint), edges_flat);
        } else {
            solver.add_custom_constraint(
                Box::new(crate::util::ReasonVerifier::new(
                    constraint,
                    cloned_constraint,
                )),
                edges_flat,
            );
        }
    }

    let room_partition = graph::borders_to_room_partition(borders);
    let rooms = &room_partition.rooms;
    let idx_in_room = &room_partition.index_in_room;
    for (room_id, room) in rooms.iter().enumerate() {
        if let Some(clue) = clues[room_id] {
            if clue == -1 {
                // no constraint for this room
                continue;
            }

            if clue > room.len() as i32 {
                // impossible to satisfy the clue
                return None;
            }

            let num_vertices = room.len();
            let mut edges = vec![];
            let mut edge_values = vec![];
            for &(y, x) in room {
                if y + 1 < h && !borders.horizontal[y][x] {
                    edges.push((idx_in_room[y][x], idx_in_room[y + 1][x]));
                    edge_values.push(is_border.horizontal.at((y, x)).clone());
                }
                if x + 1 < w && !borders.vertical[y][x] {
                    edges.push((idx_in_room[y][x], idx_in_room[y][x + 1]));
                    edge_values.push(is_border.vertical.at((y, x)).clone());
                }
            }

            #[cfg(not(test))]
            {
                let constraint = CityCountConstraint::new(num_vertices, edges, clue as usize);
                solver.add_custom_constraint(Box::new(constraint), edge_values);
            }
            #[cfg(test)]
            {
                let constraint =
                    CityCountConstraint::new(num_vertices, edges.clone(), clue as usize);
                let cloned_constraint =
                    CityCountConstraint::new(num_vertices, edges, clue as usize);

                solver.add_custom_constraint(
                    Box::new(crate::util::ReasonVerifier::new(
                        constraint,
                        cloned_constraint,
                    )),
                    edge_values,
                );
            }
        }
    }

    // ---- experimental redundant constraints (switched by SENDAI_OPT=vertex,count,twin) ----

    // wall between cell (y, x) and its neighbor in direction d (0: up, 1: down, 2: left, 3: right).
    // None means the outer frame, which is always a wall.
    let wall = |y: usize, x: usize, d: usize| -> Option<BoolExpr> {
        match d {
            0 => (y > 0).then(|| is_border.horizontal.at((y - 1, x)).expr()),
            1 => (y + 1 < h).then(|| is_border.horizontal.at((y, x)).expr()),
            2 => (x > 0).then(|| is_border.vertical.at((y, x - 1)).expr()),
            _ => (x + 1 < w).then(|| is_border.vertical.at((y, x)).expr()),
        }
    };
    const DY: [i32; 4] = [-1, 1, 0, 0];
    const DX: [i32; 4] = [0, 0, -1, 1];

    if has_opt("vertex") {
        // no dead end: an interior vertex never has exactly one wall
        for y in 0..(h - 1) {
            for x in 0..(w - 1) {
                let e = [
                    is_border.vertical.at((y, x)).expr(),
                    is_border.vertical.at((y + 1, x)).expr(),
                    is_border.horizontal.at((y, x)).expr(),
                    is_border.horizontal.at((y, x + 1)).expr(),
                ];
                for i in 0..4 {
                    let others = (0..4)
                        .filter(|&j| j != i)
                        .map(|j| e[j].clone())
                        .collect::<Vec<_>>();
                    solver.add_expr(e[i].imp(any(others)));
                }
            }
        }
    }

    if has_opt("count") {
        for (room_id, room) in rooms.iter().enumerate() {
            if let Some(clue) = clues[room_id] {
                if clue <= 0 {
                    continue;
                }
                let mut inner = vec![];
                for &(y, x) in room {
                    if y + 1 < h && !borders.horizontal[y][x] {
                        inner.push(is_border.horizontal.at((y, x)).expr());
                    }
                    if x + 1 < w && !borders.vertical[y][x] {
                        inner.push(is_border.vertical.at((y, x)).expr());
                    }
                }
                let n = room.len() as i32;
                let n_inner = inner.len() as i32;
                if clue == 1 {
                    for e in &inner {
                        solver.add_expr(!e.clone());
                    }
                } else if clue == n {
                    for e in &inner {
                        solver.add_expr(e.clone());
                    }
                } else {
                    // k cities leave a spanning forest of (n - k) open edges
                    solver.add_expr(count_true(inner.clone()).le(n_inner - (n - clue)));
                    solver.add_expr(count_true(inner).ge(clue - 1));
                }
            }
        }
    }

    if has_opt("euler") {
        // #cities = #cells - #open edges + #open 2x2 squares + #holes, so
        // #open edges - #open squares >= #cells - clue.
        for (room_id, room) in rooms.iter().enumerate() {
            if let Some(clue) = clues[room_id] {
                if clue <= 0 {
                    continue;
                }
                let mut terms = vec![];
                let mut n_sq = 0;
                for &(y, x) in room {
                    if y + 1 < h && !borders.horizontal[y][x] {
                        terms.push(!is_border.horizontal.at((y, x)).expr());
                    }
                    if x + 1 < w && !borders.vertical[y][x] {
                        terms.push(!is_border.vertical.at((y, x)).expr());
                    }
                    if y + 1 < h
                        && x + 1 < w
                        && !borders.horizontal[y][x]
                        && !borders.horizontal[y][x + 1]
                        && !borders.vertical[y][x]
                        && !borders.vertical[y + 1][x]
                    {
                        // negated "square is open": counts +1 when some edge is a wall
                        terms.push(
                            is_border.horizontal.at((y, x)).expr()
                                | is_border.horizontal.at((y, x + 1)).expr()
                                | is_border.vertical.at((y, x)).expr()
                                | is_border.vertical.at((y + 1, x)).expr(),
                        );
                        n_sq += 1;
                    }
                }
                if has_opt("eulerhi") {
                    // Upper bound of #holes. Without enclosed foreign cells, every hole holds at
                    // least two cities of this room (a city and its twin; the surrounding city is
                    // too large to be the twin), and the outermost surrounding city is in no hole:
                    // #holes <= floor((clue - 1) / 2). With enclosed foreign cells, a hole holds
                    // a foreign group or at least one city of this room.
                    let rid = room_partition.room_id[room[0].0][room[0].1];
                    let mut seen = vec![vec![false; w]; h];
                    let mut enclosed = 0;
                    for sy in 0..h {
                        for sx in 0..w {
                            if seen[sy][sx] || room_partition.room_id[sy][sx] == rid {
                                continue;
                            }
                            let mut touches_frame = false;
                            let mut stack = vec![(sy, sx)];
                            seen[sy][sx] = true;
                            while let Some((cy, cx)) = stack.pop() {
                                if cy == 0 || cx == 0 || cy == h - 1 || cx == w - 1 {
                                    touches_frame = true;
                                }
                                for dy in -1i32..=1 {
                                    for dx in -1i32..=1 {
                                        let ny = cy as i32 + dy;
                                        let nx = cx as i32 + dx;
                                        if ny < 0 || nx < 0 || ny >= h as i32 || nx >= w as i32 {
                                            continue;
                                        }
                                        let (ny, nx) = (ny as usize, nx as usize);
                                        if !seen[ny][nx] && room_partition.room_id[ny][nx] != rid {
                                            seen[ny][nx] = true;
                                            stack.push((ny, nx));
                                        }
                                    }
                                }
                            }
                            if !touches_frame {
                                enclosed += 1;
                            }
                        }
                    }
                    let max_holes = if enclosed == 0 {
                        (clue - 1) / 2
                    } else {
                        enclosed + clue - 1
                    };
                    solver.add_expr(
                        count_true(terms.clone()).le(room.len() as i32 - clue + n_sq + max_holes),
                    );
                }
                solver.add_expr(count_true(terms).ge(room.len() as i32 - clue + n_sq));
            }
        }
    }

    // upper bound of the size of a city, per room.
    // simple: cells - (clue - 1).  With "area": a city of size s needs a twin of the same size, which lies
    // in the same room (2s <= cells - (clue - 2), impossible if clue = 1) or in a room sharing an edge.
    let room_of = &room_partition.room_id;
    let mut max_size: Vec<i32> = rooms
        .iter()
        .enumerate()
        .map(|(i, room)| match clues[i] {
            Some(c) if c >= 1 => room.len() as i32 - (c - 1),
            _ => room.len() as i32,
        })
        .collect();
    let mut adj = vec![std::collections::BTreeSet::new(); rooms.len()];
    for y in 0..h {
        for x in 0..w {
            if y + 1 < h && room_of[y][x] != room_of[y + 1][x] {
                adj[room_of[y][x]].insert(room_of[y + 1][x]);
                adj[room_of[y + 1][x]].insert(room_of[y][x]);
            }
            if x + 1 < w && room_of[y][x] != room_of[y][x + 1] {
                adj[room_of[y][x]].insert(room_of[y][x + 1]);
                adj[room_of[y][x + 1]].insert(room_of[y][x]);
            }
        }
    }
    if has_opt("area") {
        let inside: Vec<i32> = rooms
            .iter()
            .enumerate()
            .map(|(i, room)| match clues[i] {
                Some(c) if c >= 2 => (room.len() as i32 - (c - 2)) / 2,
                Some(c) if c == 1 => 0,
                _ => room.len() as i32 / 2,
            })
            .collect();
        loop {
            let mut updated = false;
            for i in 0..rooms.len() {
                let outside = adj[i].iter().map(|&j| max_size[j]).max().unwrap_or(0);
                let b = max_size[i].min(inside[i].max(outside));
                if b < max_size[i] {
                    max_size[i] = b;
                    updated = true;
                }
            }
            if !updated {
                break;
            }
        }
    }

    if has_opt("prep") {
        for p in 0..rooms.len() {
            let start = std::time::Instant::now();
            let res = match prep_translated_pair(h, w, rooms, room_of, clues, &adj, &max_size, p) {
                Some(res) => res,
                None => continue,
            };
            let cands = &res.candidates;
            let mut fixed = 0;
            PREP_STAT.with(|c| {
                c.set((
                    c.get().0 + 1,
                    c.get().1 + cands.len(),
                    c.get().2 + (clues[p].unwrap() >= 3) as usize,
                ))
            });
            if cands.is_empty() {
                solver.add_expr(FALSE);
            } else {
                let sels: Vec<BoolExpr> = if cands.len() > 1 && cands.len() <= 64 {
                    (0..cands.len()).map(|_| solver.bool_var().expr()).collect()
                } else {
                    vec![]
                };
                if !sels.is_empty() {
                    solver.add_expr(any(sels.clone()));
                }
                for y in 0..h {
                    for x in 0..w {
                        for (dy, dx) in [(1, 0), (0, 1)] {
                            let (y2, x2) = (y + dy, x + dx);
                            if y2 >= h
                                || x2 >= w
                                || room_of[y][x] != room_of[y2][x2]
                                || cands[0][y * w + x] < 0
                            {
                                continue;
                            }
                            let e = if dy == 1 {
                                is_border.horizontal.at((y, x)).expr()
                            } else {
                                is_border.vertical.at((y, x)).expr()
                            };
                            let walls: Vec<bool> = cands
                                .iter()
                                .map(|ids| ids[y * w + x] != ids[y2 * w + x2])
                                .collect();
                            if walls.iter().all(|&b| b == walls[0]) {
                                solver.add_expr(if walls[0] { e } else { !e });
                                fixed += 1;
                            } else {
                                for (sel, &b) in sels.iter().zip(&walls) {
                                    solver.add_expr(sel.imp(if b {
                                        e.clone()
                                    } else {
                                        !e.clone()
                                    }));
                                }
                            }
                        }
                    }
                }
            }
            if std::env::var("SENDAI_INFO").is_ok() {
                eprintln!(
                    "info: prep room of {} cells, {} cities: {} leaves, {} candidates, {} borders fixed, {:.4}s",
                    rooms[p].len(),
                    clues[p].unwrap(),
                    res.leaves,
                    cands.len(),
                    fixed,
                    start.elapsed().as_secs_f64()
                );
            }
        }
    }

    if has_opt("tj") {
        // Euler's formula on the lines of a room (its boundary included):
        //   cities - 1 = islands - merges + (T-junctions) / 2 + (crossings),
        // where a junction on the boundary counts each attached inner line as 1/2, "islands" are the groups of
        // lines not connected to the boundary and "merges" (<= boundary components - 1) are the boundary
        // components joined by lines.  Hence  sum(gain) <= 2 (clue - 1 + boundary components - 1).
        let hi = h as i32;
        let wi = w as i32;
        for (room_id, _room) in rooms.iter().enumerate() {
            let clue = match clues[room_id] {
                Some(c) if c >= 1 => c,
                _ => continue,
            };
            let in_room = |y: i32, x: i32| {
                0 <= y && y < hi && 0 <= x && x < wi && room_of[y as usize][x as usize] == room_id
            };
            let mut terms: Vec<BoolExpr> = vec![];
            let mut bterms: Vec<BoolExpr> = vec![];
            let mut uf = UnionFind::new((h + 1) * (w + 1));
            let mut on_boundary = vec![false; (h + 1) * (w + 1)];
            for vy in 0..=hi {
                for vx in 0..=wi {
                    // cells around the vertex: NW, NE, SW, SE
                    let c = [
                        in_room(vy - 1, vx - 1),
                        in_room(vy - 1, vx),
                        in_room(vy, vx - 1),
                        in_room(vy, vx),
                    ];
                    if !c.iter().any(|&v| v) {
                        continue;
                    }
                    let vid = (vy as usize) * (w + 1) + vx as usize;
                    // (cell a, cell b, other end of the edge)
                    let edges = [
                        (0, 1, (vy - 1, vx)),
                        (2, 3, (vy + 1, vx)),
                        (0, 2, (vy, vx - 1)),
                        (1, 3, (vy, vx + 1)),
                    ];
                    let mut inner = vec![];
                    let mut deg0 = 0;
                    for (k, &(a, b, (oy, ox))) in edges.iter().enumerate() {
                        if c[a] != c[b] {
                            deg0 += 1;
                            on_boundary[vid] = true;
                            let oid = (oy as usize) * (w + 1) + ox as usize;
                            uf.unite(vid, oid);
                        } else if c[a] && c[b] {
                            let (y, x) = (vy as usize, vx as usize);
                            inner.push(match k {
                                0 => is_border.vertical.at((y - 1, x - 1)).expr(),
                                1 => is_border.vertical.at((y, x - 1)).expr(),
                                2 => is_border.horizontal.at((y - 1, x - 1)).expr(),
                                _ => is_border.horizontal.at((y - 1, x)).expr(),
                            });
                        }
                    }
                    if deg0 == 0 {
                        // inner vertex: 3 lines = one T-junction (gain 1), 4 lines = a crossing (gain 2)
                        let g1 = solver.bool_var().expr();
                        let g2 = solver.bool_var().expr();
                        solver.add_expr(g1.iff(count_true(inner.clone()).ge(3)));
                        solver.add_expr(g2.iff(count_true(inner.clone()).ge(4)));
                        terms.push(g1);
                        terms.push(g2);
                    } else {
                        bterms.extend(inner.clone());
                        terms.extend(inner);
                    }
                }
            }
            let mut roots = std::collections::BTreeSet::new();
            for v in 0..((h + 1) * (w + 1)) {
                if on_boundary[v] {
                    roots.insert(uf.find(v));
                }
            }
            let comps = roots.len() as i32;
            solver.add_expr(count_true(terms.clone()).le(2 * (clue - 1 + comps - 1)));
            if comps == 1 && rooms.len() == 1 && has_opt("tjx") {
                // the whole board is one room.  A city S around an island has a twin S + t in this room,
                // which also surrounds an island; each island holds at least two cities.  So islands need
                // clue >= 6, and with clue <= 7 the lines connected to the frame make exactly two faces
                // (S and S + t; a third one would need a twin of the shape of S), i.e. at most two lines
                // leave the frame.
                if clue <= 5 {
                    solver.add_expr(count_true(terms).ge(2 * (clue - 1)));
                } else if clue <= 7 {
                    solver.add_expr(count_true(terms.clone()).ge(2 * (clue - 1) - 4));
                    solver.add_expr(
                        count_true(terms)
                            .le(2 * (clue - 1) - 1)
                            .imp(count_true(bterms).le(2)),
                    );
                } else {
                    solver.add_expr(count_true(terms).ge(2 * (clue - 1) - 2 * ((clue - 2) / 2)));
                }
            } else if comps == 1 && !has_opt("tjlo") {
                // an island of lines holds at least two cities (a single enclosed city has no twin)
                solver.add_expr(count_true(terms).ge(2 * (clue - 1) - 2 * ((clue - 1) / 2)));
            }
        }
    }

    let city_cap = if has_opt("city") && has_opt("ctouch") {
        Some(translation_line_cap(h, w, room_of, false))
    } else {
        None
    };
    if has_opt("label") || has_opt("city") {
        // number the cities of a clued room 1..=clue in the order of their first cells
        for (room_id, room) in rooms.iter().enumerate() {
            let clue = match clues[room_id] {
                Some(c) if c >= 2 && (c as usize) < room.len() => c,
                _ => continue,
            };
            let n = room.len();
            let labels = (0..n)
                .map(|i| solver.int_var(1, clue.min(i as i32 + 1)))
                .collect::<Vec<_>>();
            let mut prev_max = labels[0].expr();
            for i in 1..n {
                solver.add_expr(labels[i].le(prev_max.clone() + 1));
                let m = solver.int_var(1, clue.min(i as i32 + 1));
                solver.add_expr(m.ge(labels[i].expr()));
                solver.add_expr(m.ge(prev_max.clone()));
                solver.add_expr(m.eq(labels[i].expr()) | m.eq(prev_max.clone()));
                prev_max = m.expr();
            }
            solver.add_expr(prev_max.eq(clue));

            let mut g = graph::Graph::new(n);
            for &(y, x) in room {
                let a = &labels[idx_in_room[y][x]];
                if y + 1 < h && !borders.horizontal[y][x] {
                    let b = &labels[idx_in_room[y + 1][x]];
                    solver.add_expr(is_border.horizontal.at((y, x)).iff(a.ne(b.expr())));
                    g.add_edge(idx_in_room[y][x], idx_in_room[y + 1][x]);
                }
                if x + 1 < w && !borders.vertical[y][x] {
                    let b = &labels[idx_in_room[y][x + 1]];
                    solver.add_expr(is_border.vertical.at((y, x)).iff(a.ne(b.expr())));
                    g.add_edge(idx_in_room[y][x], idx_in_room[y][x + 1]);
                }
            }
            for j in 1..=clue {
                let active = labels.iter().map(|l| l.eq(j)).collect::<Vec<_>>();
                graph::active_vertices_connected(&mut solver, active, &g);
            }

            if has_opt("city") {
                // city j of this room has a translation t such that (city j) + t is also a city.
                // Astra's rule: a connected S disjoint from S + t is disjoint from S + m t for every m != 0.
                let ms = max_size[room_id];
                let hi = h as i32;
                let wi = w as i32;
                let inb = |y: i32, x: i32| 0 <= y && y < hi && 0 <= x && x < wi;
                let mut ts = vec![];
                for ty in (1 - hi)..hi {
                    for tx in (1 - wi)..wi {
                        if (ty, tx) == (0, 0) || ty.abs() + tx.abs() > ms {
                            continue;
                        }
                        if room.iter().any(|&(y, x)| {
                            let (y2, x2) = (y as i32 + ty, x as i32 + tx);
                            inb(y2, x2)
                                && ty.abs() + tx.abs()
                                    <= max_size[room_of[y2 as usize][x2 as usize]]
                                && city_cap.as_ref().is_none_or(|cap| {
                                    // "ctouch": the same pruning as `tprune` of the cell model
                                    let d = ty.abs() + tx.abs();
                                    d <= cap[&(ty, tx)][y][x]
                                        && d <= cap[&(-ty, -tx)][y2 as usize][x2 as usize]
                                })
                        }) {
                            ts.push((ty, tx));
                        }
                    }
                }
                let cap: usize = std::env::var("SENDAI_CITY_CAP")
                    .ok()
                    .and_then(|v| v.parse().ok())
                    .unwrap_or(1_000_000);
                if std::env::var("SENDAI_INFO").is_ok() {
                    eprintln!(
                        "info: room of {} cells, {} cities: {} translations, city model {}",
                        n,
                        clue,
                        ts.len(),
                        n * clue as usize * ts.len() <= cap
                    );
                }
                if n * clue as usize * ts.len() <= cap {
                    let lab: Vec<Vec<BoolExpr>> = (0..n)
                        .map(|i| {
                            (1..=clue.min(i as i32 + 1))
                                .map(|j| {
                                    let b = solver.bool_var().expr();
                                    solver.add_expr(b.iff(labels[i].eq(j)));
                                    b
                                })
                                .collect()
                        })
                        .collect();
                    let use_size = has_opt("size");
                    let mut sz = vec![];
                    if use_size {
                        // sz[j]: number of cells of city j.  A city needs a twin of the same size:
                        // another city of this room, or a city of a room sharing an edge.
                        let outside = adj[room_id].iter().map(|&q| max_size[q]).max().unwrap_or(0);
                        for j in 0..(clue as usize) {
                            let v = solver.int_var(1, ms);
                            let members = (0..n)
                                .filter(|&i| j < lab[i].len())
                                .map(|i| lab[i][j].clone())
                                .collect::<Vec<_>>();
                            solver.add_expr(v.eq(count_true(members)));
                            sz.push(v);
                        }
                        for j in 0..(clue as usize) {
                            let mut alt = vec![sz[j].le(outside)];
                            for j2 in 0..(clue as usize) {
                                if j2 != j {
                                    alt.push(sz[j].eq(sz[j2].expr()));
                                }
                            }
                            solver.add_expr(any(alt));
                        }
                    }
                    let mut xs_all: Vec<Vec<BoolExpr>> = vec![];
                    for j in 0..(clue as usize) {
                        let xs = ts
                            .iter()
                            .map(|_| solver.bool_var().expr())
                            .collect::<Vec<_>>();
                        solver.add_expr(any(xs.clone()));
                        xs_all.push(xs.clone());
                        if use_size {
                            for (ti, &(ty, tx)) in ts.iter().enumerate() {
                                // cells that may belong to a city with twin t, and the number of lines {c + m t} they meet
                                let mut reps = std::collections::BTreeSet::new();
                                for &(y, x) in room {
                                    let (y2, x2) = (y as i32 + ty, x as i32 + tx);
                                    if !inb(y2, x2)
                                        || ty.abs() + tx.abs()
                                            > max_size[room_of[y2 as usize][x2 as usize]]
                                    {
                                        continue;
                                    }
                                    let (mut ry, mut rx) = (y as i32, x as i32);
                                    while inb(ry - ty, rx - tx) {
                                        ry -= ty;
                                        rx -= tx;
                                    }
                                    reps.insert((ry, rx));
                                }
                                let lines = reps.len() as i32;
                                let dist = ty.abs() + tx.abs();
                                if dist > lines {
                                    solver.add_expr(!xs[ti].clone());
                                } else {
                                    solver.add_expr(xs[ti].imp(sz[j].ge(dist) & sz[j].le(lines)));
                                }
                            }
                        }
                        for (ti, &(ty, tx)) in ts.iter().enumerate() {
                            for (i, &(y, x)) in room.iter().enumerate() {
                                if j >= lab[i].len() {
                                    continue;
                                }
                                let both = lab[i][j].clone() & xs[ti].clone();
                                let (y2, x2) = (y as i32 + ty, x as i32 + tx);
                                if !inb(y2, x2)
                                    || ty.abs() + tx.abs()
                                        > max_size[room_of[y2 as usize][x2 as usize]]
                                {
                                    solver.add_expr(!both);
                                    continue;
                                }
                                let (y2, x2) = (y2 as usize, x2 as usize);
                                for d in 0..4 {
                                    match (wall(y, x, d), wall(y2, x2, d)) {
                                        (None, None) => (),
                                        (None, Some(b)) => solver.add_expr(both.imp(b)),
                                        (Some(a), None) => solver.add_expr(both.imp(a)),
                                        (Some(a), Some(b)) => solver.add_expr(both.imp(a.iff(b))),
                                    }
                                }
                                if !has_opt("noorbit") {
                                    let mut m = 1;
                                    loop {
                                        let (y3, x3) = (y as i32 + ty * m, x as i32 + tx * m);
                                        if !inb(y3, x3) {
                                            break;
                                        }
                                        let (y3, x3) = (y3 as usize, x3 as usize);
                                        if room_of[y3][x3] == room_id {
                                            let i3 = idx_in_room[y3][x3];
                                            if j < lab[i3].len() {
                                                solver
                                                    .add_expr(!(both.clone() & lab[i3][j].clone()));
                                            }
                                        }
                                        m += 1;
                                    }
                                }
                            }
                        }
                    }
                    let kk = clue as usize;
                    if has_opt("pair") && n * kk * kk * ts.len() <= cap * 5 {
                        // name the twin: pr = "city j + t is city j2" (both in this room), or the twin is outside
                        let mut in_room_idx = std::collections::BTreeMap::new();
                        for (i, &(y, x)) in room.iter().enumerate() {
                            in_room_idx.insert((y as i32, x as i32), i);
                        }
                        let mut touch = vec![vec![None; kk]; kk];
                        for j in 0..kk {
                            for j2 in 0..kk {
                                if j == j2 {
                                    continue;
                                }
                                let mut alts = vec![];
                                for (i, &(y, x)) in room.iter().enumerate() {
                                    for (dy, dx) in [(1, 0), (0, 1), (-1, 0), (0, -1)] {
                                        if let Some(&i2) =
                                            in_room_idx.get(&(y as i32 + dy, x as i32 + dx))
                                        {
                                            if j < lab[i].len() && j2 < lab[i2].len() {
                                                alts.push(lab[i][j].clone() & lab[i2][j2].clone());
                                            }
                                        }
                                    }
                                }
                                let a = solver.bool_var().expr();
                                solver.add_expr(a.imp(any(alts)));
                                touch[j][j2] = Some(a);
                            }
                        }
                        let has_outside = !adj[room_id].is_empty();
                        for j in 0..kk {
                            for (ti, &(ty, tx)) in ts.iter().enumerate() {
                                let mut alts = vec![];
                                for j2 in 0..kk {
                                    if j2 == j {
                                        continue;
                                    }
                                    let pr = solver.bool_var().expr();
                                    solver.add_expr(pr.imp(touch[j][j2].clone().unwrap()));
                                    for (i, &(y, x)) in room.iter().enumerate() {
                                        if j < lab[i].len() {
                                            match in_room_idx.get(&(y as i32 + ty, x as i32 + tx)) {
                                                Some(&i2) if j2 < lab[i2].len() => solver.add_expr(
                                                    (pr.clone() & lab[i][j].clone())
                                                        .imp(lab[i2][j2].clone()),
                                                ),
                                                _ => solver
                                                    .add_expr(!(pr.clone() & lab[i][j].clone())),
                                            }
                                        }
                                        if j2 < lab[i].len() {
                                            match in_room_idx.get(&(y as i32 - ty, x as i32 - tx)) {
                                                Some(&i0) if j < lab[i0].len() => solver.add_expr(
                                                    (pr.clone() & lab[i][j2].clone())
                                                        .imp(lab[i0][j].clone()),
                                                ),
                                                _ => solver
                                                    .add_expr(!(pr.clone() & lab[i][j2].clone())),
                                            }
                                        }
                                    }
                                    alts.push(pr);
                                }
                                if has_outside {
                                    let o = solver.bool_var().expr();
                                    for (i, &(y, x)) in room.iter().enumerate() {
                                        if j < lab[i].len()
                                            && in_room_idx
                                                .contains_key(&(y as i32 + ty, x as i32 + tx))
                                        {
                                            solver.add_expr(!(o.clone() & lab[i][j].clone()));
                                        }
                                    }
                                    alts.push(o);
                                }
                                solver.add_expr(xs_all[j][ti].imp(any(alts)));
                            }
                        }
                    }
                }
            }
        }
    }

    if has_opt("twin") {
        // twin[(y, x)][t] : the city containing (y, x), translated by t, is also a city
        // (and |t|_1 <= size of the city, which holds for an adjacent twin).
        let mut twin: Vec<Vec<std::collections::BTreeMap<(i32, i32), BoolExpr>>> =
            vec![vec![std::collections::BTreeMap::new(); w]; h];
        // "tprune": a city S with twin t lies in A = {c in its room : c + t in one room Q}, is connected there,
        // and has at most one cell on each line {c + m t}.  So |t|_1 <= |S| <= (lines met by the part of A around c).
        let tprune = has_opt("tprune");
        // "share": "the city of c, moved by t, is a city" and "the city of c + t, moved by -t, is a city" are one variable
        let share = has_opt("share");
        let twin4 = has_opt("twin4");
        let line_cap = if tprune {
            translation_line_cap(h, w, room_of, has_opt("notouch"))
        } else {
            std::collections::BTreeMap::new()
        };
        for y in 0..h {
            for x in 0..w {
                for y2 in 0..h {
                    for x2 in 0..w {
                        if (y, x) == (y2, x2) {
                            continue;
                        }
                        let ty = y2 as i32 - y as i32;
                        let tx = x2 as i32 - x as i32;
                        let lim = max_size[room_of[y][x]].min(max_size[room_of[y2][x2]]);
                        if ty.abs() + tx.abs() > lim {
                            continue;
                        }
                        if tprune
                            && (ty.abs() + tx.abs() > line_cap[&(ty, tx)][y][x]
                                || ty.abs() + tx.abs() > line_cap[&(-ty, -tx)][y2][x2])
                        {
                            continue;
                        }
                        let v = match twin[y2][x2].get(&(-ty, -tx)) {
                            Some(v2) if share => v2.clone(),
                            _ => solver.bool_var().expr(),
                        };
                        twin[y][x].insert((ty, tx), v);
                    }
                }
                if twin[y][x].is_empty() {
                    solver.add_expr(FALSE);
                } else {
                    solver.add_expr(any(twin[y][x].values().cloned().collect::<Vec<_>>()));
                }
            }
        }
        if std::env::var("SENDAI_INFO").is_ok() {
            let n: usize = twin.iter().flatten().map(|m| m.len()).sum();
            eprintln!("info: twin vars {} ({} per cell)", n, n / (h * w));
        }
        if let Ok(spec) = std::env::var("SENDAI_CUBE") {
            // experimental: "y,x,i;..." takes the i-th translation of the cell (y, x) and rejects the ones before
            // it, so the cubes i = 0, 1, ... of one cell split the search without overlap.
            for item in spec.split(';') {
                let v: Vec<usize> = item.split(',').map(|s| s.parse().unwrap()).collect();
                let keys: Vec<(i32, i32)> = twin[v[0]][v[1]].keys().cloned().collect();
                eprintln!(
                    "info: cube cell ({}, {}) has {} translations, taking {:?}",
                    v[0],
                    v[1],
                    keys.len(),
                    keys.get(v[2])
                );
                if v[2] >= keys.len() {
                    solver.add_expr(FALSE);
                    continue;
                }
                for key in &keys[..v[2]] {
                    solver.add_expr(!twin[v[0]][v[1]][key].clone());
                }
                solver.add_expr(twin[v[0]][v[1]][&keys[v[2]]].clone());
            }
        }
        if let Ok(spec) = std::env::var("SENDAI_TWINSET") {
            // experimental: "y,x:ty,tx|ty,tx;..." (or "@file" holding it) keeps only the listed translations of the
            // cell (y, x): the city of (y, x), moved by one of them, is a city.  For the deductions of another solver.
            let spec = match spec.strip_prefix('@') {
                Some(file) => std::fs::read_to_string(file).unwrap(),
                None => spec,
            };
            let mut cells = 0;
            let mut removed = 0;
            for item in spec.split(|c: char| c == ';' || c == '\n') {
                let item = item.trim();
                if item.is_empty() {
                    continue;
                }
                let (cell, list) = item.split_once(':').unwrap();
                let c: Vec<usize> = cell.split(',').map(|s| s.trim().parse().unwrap()).collect();
                let allowed: std::collections::BTreeSet<(i32, i32)> = list
                    .split('|')
                    .filter(|s| !s.trim().is_empty())
                    .map(|s| {
                        let v: Vec<i32> = s.split(',').map(|s| s.trim().parse().unwrap()).collect();
                        (v[0], v[1])
                    })
                    .collect();
                cells += 1;
                for (key, v) in &twin[c[0]][c[1]] {
                    if !allowed.contains(key) {
                        solver.add_expr(!v.clone());
                        removed += 1;
                    }
                }
            }
            eprintln!(
                "info: twinset on {} cells removes {} translations",
                cells, removed
            );
        }
        for y in 0..h {
            for x in 0..w {
                for (&(ty, tx), v) in &twin[y][x] {
                    let y2 = (y as i32 + ty) as usize;
                    let x2 = (x as i32 + tx) as usize;
                    if share && (y2, x2) < (y, x) {
                        // the same variable: the clauses were added from the other side
                        continue;
                    }
                    for d in 0..4 {
                        let w1 = wall(y, x, d);
                        let w2 = wall(y2, x2, d);
                        if twin4 {
                            // "twin4": with v2 = the same translation at the neighbor, the six clauses
                            // v -> (a <-> b), v & !a -> v2 (and the same from the neighbor) are equivalent to four
                            if let (Some(a), Some(b)) = (&w1, &w2) {
                                let ny = (y as i32 + DY[d]) as usize;
                                let nx = (x as i32 + DX[d]) as usize;
                                if let Some(v2) = twin[ny][nx].get(&(ty, tx)) {
                                    if d == 1 || d == 3 {
                                        solver.add_expr((v.clone() & a.clone()).imp(b.clone()));
                                        solver.add_expr((v.clone() & !a.clone()).imp(v2.clone()));
                                    } else {
                                        solver.add_expr((v.clone() & b.clone()).imp(a.clone()));
                                        solver.add_expr((v.clone() & !b.clone()).imp(v2.clone()));
                                    }
                                    if (DY[d], DX[d]) == (ty, tx) {
                                        solver.add_expr(v.imp(a.clone()));
                                    }
                                    continue;
                                }
                            }
                        }
                        match (&w1, &w2) {
                            (None, None) => (),
                            (None, Some(b)) => solver.add_expr(v.imp(b.clone())),
                            (Some(a), None) => solver.add_expr(v.imp(a.clone())),
                            (Some(a), Some(b)) => solver.add_expr(v.imp(a.iff(b.clone()))),
                        }
                        if let Some(a) = &w1 {
                            let ny = (y as i32 + DY[d]) as usize;
                            let nx = (x as i32 + DX[d]) as usize;
                            match twin[ny][nx].get(&(ty, tx)) {
                                Some(v2) => {
                                    solver.add_expr((v.clone() & !a.clone()).imp(v2.clone()))
                                }
                                None => solver.add_expr(v.imp(a.clone())),
                            }
                            if (DY[d], DX[d]) == (ty, tx) {
                                // the twin starts at the neighbor: they are different cities
                                solver.add_expr(v.imp(a.clone()));
                            }
                        }
                    }
                    if let Some(v2) = twin[y2][x2].get(&(-ty, -tx)) {
                        solver.add_expr(v.imp(v2.clone()));
                    }
                }
            }
        }
        if let Ok(spec) = std::env::var("SENDAI_TWINLIST") {
            // experimental: "y,x" lists the translations that keep a cell of the prefecture of (y, x) inside it
            let v: Vec<usize> = spec.split(',').map(|s| s.trim().parse().unwrap()).collect();
            let r = room_of[v[0]][v[1]];
            let mut ts = std::collections::BTreeSet::new();
            for &(y, x) in rooms[r].iter() {
                for &(ty, tx) in twin[y][x].keys() {
                    if (ty, tx) > (0, 0)
                        && room_of[(y as i32 + ty) as usize][(x as i32 + tx) as usize] == r
                    {
                        ts.insert((ty, tx));
                    }
                }
            }
            let list: Vec<String> = ts.iter().map(|t| format!("{},{}", t.0, t.1)).collect();
            eprintln!("info: twinlist {} {}", ts.len(), list.join(" "));
        }
        if let Ok(spec) = std::env::var("SENDAI_TWINANY") {
            // experimental: "y,x,ty,tx" requires two cities S and S + (ty, tx) inside the prefecture of (y, x)
            let v: Vec<i32> = spec.split(',').map(|s| s.trim().parse().unwrap()).collect();
            let r = room_of[v[0] as usize][v[1] as usize];
            let mut some = vec![];
            for &(y, x) in rooms[r].iter() {
                for t in [(v[2], v[3]), (-v[2], -v[3])] {
                    if let Some(x1) = twin[y][x].get(&t) {
                        if room_of[(y as i32 + t.0) as usize][(x as i32 + t.1) as usize] == r {
                            some.push(x1.clone());
                        }
                    }
                }
            }
            eprintln!("info: twinany over {} cells", some.len());
            solver.add_expr(any(some));
        }
        if has_opt("tcount") {
            // "tcount": pick one twin for every city.  sel[c][t] = "t is the picked translation of the city of c":
            // it is a twin of the cell, and the cells of a city share it.  A prefecture with k cities uses at most
            // k different picked translations.  (The count of cities becomes a count of translations, which the
            // SAT solver can propagate through the cells.)
            let min_cells: usize = std::env::var("SENDAI_TCOUNT_MIN")
                .ok()
                .and_then(|v| v.parse().ok())
                .unwrap_or(0);
            // experimental: SENDAI_TCOUNT_EXT forbids picking a twin inside the same prefecture ("every city of
            // the prefecture has a twin outside").  The other case is covered by SENDAI_TWINANY.
            let tcount_ext = std::env::var("SENDAI_TCOUNT_EXT").is_ok();
            // experimental: SENDAI_PICKROOM="y,x" names a prefecture, and SENDAI_TCOUNT_INT="ty,tx|ty,tx|..." (or
            // "none") lists the only translations its cities may pick inside it.
            let parse_classes = |text: &str| -> std::collections::BTreeSet<(i32, i32)> {
                text.split('|')
                    .filter(|t| t.contains(','))
                    .map(|t| {
                        let v: Vec<i32> = t.split(',').map(|s| s.trim().parse().unwrap()).collect();
                        (v[0], v[1])
                    })
                    .collect()
            };
            let pick_room: Option<usize> = std::env::var("SENDAI_PICKROOM").ok().map(|v| {
                let c: Vec<usize> = v.split(',').map(|s| s.trim().parse().unwrap()).collect();
                room_of[c[0]][c[1]]
            });
            let tcount_int = std::env::var("SENDAI_TCOUNT_INT")
                .ok()
                .map(|v| parse_classes(&v));
            // experimental: SENDAI_TCOUNT_PICKS="ty,tx|..." lists every translation (with its sign, inside or
            // outside) that the cities of the prefecture of SENDAI_PICKROOM may pick.
            let tcount_picks = std::env::var("SENDAI_TCOUNT_PICKS")
                .ok()
                .map(|v| parse_classes(&v));
            // experimental: SENDAI_TCOUNT_MAX="ty,tx,n|..." lets at most n cities of that prefecture pick the
            // translation (needs "tline")
            let tcount_max: std::collections::BTreeMap<(i32, i32), i32> =
                std::env::var("SENDAI_TCOUNT_MAX")
                    .unwrap_or_default()
                    .split('|')
                    .filter(|t| t.contains(','))
                    .map(|t| {
                        let v: Vec<i32> = t.split(',').map(|s| s.trim().parse().unwrap()).collect();
                        ((v[0], v[1]), v[2])
                    })
                    .collect();
            for (i, room) in rooms.iter().enumerate() {
                let k = match clues[i] {
                    Some(c) if c >= 1 => c,
                    _ => continue,
                };
                if k as usize >= room.len() || room.len() < min_cells {
                    continue;
                }
                let mut sel: std::collections::BTreeMap<
                    (usize, usize),
                    std::collections::BTreeMap<(i32, i32), BoolExpr>,
                > = std::collections::BTreeMap::new();
                for &(y, x) in room.iter() {
                    let mut m = std::collections::BTreeMap::new();
                    for (&t, v) in &twin[y][x] {
                        if let (Some(only), true) = (&tcount_picks, pick_room == Some(i)) {
                            if !only.contains(&t) {
                                continue;
                            }
                        }
                        if room_of[(y as i32 + t.0) as usize][(x as i32 + t.1) as usize] == i {
                            if tcount_ext {
                                continue;
                            }
                            if let (Some(allowed), true) = (&tcount_int, pick_room == Some(i)) {
                                if !allowed.contains(&t) && !allowed.contains(&(-t.0, -t.1)) {
                                    continue;
                                }
                            }
                        }
                        let s = solver.bool_var().expr();
                        solver.add_expr(s.imp(v.clone()));
                        m.insert(t, s);
                    }
                    solver.add_expr(any(m.values().cloned().collect::<Vec<_>>()));
                    sel.insert((y, x), m);
                }
                let inside = |y: usize, x: usize, t: (i32, i32)| {
                    room_of[(y as i32 + t.0) as usize][(x as i32 + t.1) as usize] == i
                };
                if has_opt("tpref") {
                    // "tpref": a city that has a twin outside the prefecture picks one of those (no loss: the
                    // picks are ours to choose).  So a pick inside means that the city has no twin outside.
                    for &(y, x) in room.iter() {
                        let outer: Vec<BoolExpr> = twin[y][x]
                            .iter()
                            .filter(|(&t, _)| !inside(y, x, t))
                            .map(|(_, v)| v.clone())
                            .collect();
                        if outer.is_empty() {
                            continue;
                        }
                        let e = solver.bool_var().expr();
                        for v in outer {
                            solver.add_expr(v.imp(e.clone()));
                        }
                        for (&t, s) in &sel[&(y, x)] {
                            if inside(y, x, t) {
                                solver.add_expr(s.imp(!e.clone()));
                            }
                        }
                    }
                }
                if let (Ok(spec), true) = (std::env::var("SENDAI_PICKANY"), pick_room == Some(i)) {
                    // experimental: "ty,tx|ty,tx;..." (with SENDAI_PICKROOM="y,x"): for every clause, some city of
                    // the prefecture picks one of the listed translations (or its opposite) inside the prefecture
                    for clause in spec.split(';').filter(|c| !c.trim().is_empty()) {
                        let ts = parse_classes(clause);
                        let mut some = vec![];
                        for &(y, x) in room.iter() {
                            for (&t, s) in &sel[&(y, x)] {
                                if inside(y, x, t)
                                    && (ts.contains(&t) || ts.contains(&(-t.0, -t.1)))
                                {
                                    some.push(s.clone());
                                }
                            }
                        }
                        eprintln!("info: pickany over {} picks", some.len());
                        solver.add_expr(any(some));
                    }
                }
                let mut used: std::collections::BTreeMap<(i32, i32), Vec<BoolExpr>> =
                    std::collections::BTreeMap::new();
                let mut used_at: std::collections::BTreeMap<(i32, i32), Vec<(i32, i32, BoolExpr)>> =
                    std::collections::BTreeMap::new();
                for &(y, x) in room.iter() {
                    for (&t, s) in &sel[&(y, x)] {
                        used.entry(t).or_default().push(s.clone());
                        used_at
                            .entry(t)
                            .or_default()
                            .push((y as i32, x as i32, s.clone()));
                        for d in 0..4 {
                            if let Some(a) = wall(y, x, d) {
                                let ny = (y as i32 + DY[d]) as usize;
                                let nx = (x as i32 + DX[d]) as usize;
                                if room_of[ny][nx] != i {
                                    continue;
                                }
                                match sel[&(ny, nx)].get(&t) {
                                    Some(s2) => solver.add_expr((s.clone() & !a).imp(s2.clone())),
                                    None => solver.add_expr(s.imp(a)),
                                }
                            }
                        }
                    }
                }
                let n_used = used.len();
                let mut us = vec![];
                for (_, list) in used {
                    let u = solver.bool_var().expr();
                    for s in list {
                        solver.add_expr(s.imp(u.clone()));
                    }
                    us.push(u);
                }
                if std::env::var("SENDAI_INFO").is_ok() {
                    eprintln!(
                        "info: tcount room of {} cells, {} cities: {} translations",
                        room.len(),
                        k,
                        n_used
                    );
                }
                if us.len() > k as usize {
                    solver.add_expr(count_true(us).le(k));
                }
                if has_opt("tline") {
                    // "tline": a city with the twin t has at most one cell on each line {c + m t}, so the cells
                    // of one line that pick t lie in different cities.  m[t] bounds them on every line, and the
                    // m[t] add up to at most k: the cities are counted, not only the translations.
                    let mut ms = vec![];
                    for (&(ty, tx), list) in &used_at {
                        let hi = match (pick_room == Some(i), tcount_max.get(&(ty, tx))) {
                            (true, Some(&n)) => n.min(k),
                            _ => k,
                        };
                        let m = solver.int_var(0, hi);
                        let (ay, ax) = if ty < 0 || (ty == 0 && tx < 0) {
                            (-ty, -tx)
                        } else {
                            (ty, tx)
                        };
                        let mut lines: std::collections::BTreeMap<(i32, i32), Vec<BoolExpr>> =
                            std::collections::BTreeMap::new();
                        for (y, x, s) in list {
                            let rep = if ay != 0 {
                                let q = y.div_euclid(ay);
                                (y - q * ay, x - q * ax)
                            } else {
                                let q = x.div_euclid(ax);
                                (*y, x - q * ax)
                            };
                            lines.entry(rep).or_default().push(s.clone());
                        }
                        for (_, l) in lines {
                            solver.add_expr(count_true(l).le(m.expr()));
                        }
                        ms.push(m.expr());
                    }
                    solver.add_expr(sum(ms).le(k));
                }
            }
        }
    }

    if has_opt("poly") {
        // "poly": a closed city of at most N cells is spelled out.  closed[p] <=> (every side of the placed
        // polyomino p is a wall and every border inside it is open), and closed[p] => closed[p + t] for one of
        // the translations t that make p + t touch p.  The lazy check finds the same thing, one city at a time.
        let max_cells: usize = std::env::var("SENDAI_POLY")
            .ok()
            .and_then(|v| v.parse().ok())
            .unwrap_or(4);
        let mut shapes: std::collections::BTreeSet<Vec<(i32, i32)>> =
            std::collections::BTreeSet::new();
        let mut frontier = vec![vec![(0i32, 0i32)]];
        shapes.insert(frontier[0].clone());
        for _ in 1..max_cells {
            let mut next = vec![];
            for shape in &frontier {
                for &(cy, cx) in shape {
                    for d in 0..4 {
                        let cell = (cy + DY[d], cx + DX[d]);
                        if shape.contains(&cell) {
                            continue;
                        }
                        let mut grown = shape.clone();
                        grown.push(cell);
                        let my = grown.iter().map(|c| c.0).min().unwrap();
                        let mx = grown.iter().map(|c| c.1).min().unwrap();
                        for c in grown.iter_mut() {
                            *c = (c.0 - my, c.1 - mx);
                        }
                        grown.sort();
                        if shapes.insert(grown.clone()) {
                            next.push(grown);
                        }
                    }
                }
            }
            frontier = next;
        }
        // placements inside the board and inside one room, keyed by (shape, offset)
        let shapes: Vec<Vec<(i32, i32)>> = shapes.into_iter().collect();
        let fits = |shape: &[(i32, i32)], oy: i32, ox: i32| -> bool {
            let mut room = usize::MAX;
            for &(cy, cx) in shape {
                let (y, x) = (cy + oy, cx + ox);
                if y < 0 || y >= h as i32 || x < 0 || x >= w as i32 {
                    return false;
                }
                let r = room_of[y as usize][x as usize];
                if room != usize::MAX && room != r {
                    return false;
                }
                room = r;
            }
            true
        };
        let mut closed: std::collections::BTreeMap<(usize, i32, i32), BoolExpr> =
            std::collections::BTreeMap::new();
        for (si, shape) in shapes.iter().enumerate() {
            for oy in 0..h as i32 {
                for ox in 0..w as i32 {
                    if !fits(shape, oy, ox) {
                        continue;
                    }
                    let mut lits: Vec<BoolExpr> = vec![];
                    for &(cy, cx) in shape {
                        let (y, x) = ((cy + oy) as usize, (cx + ox) as usize);
                        for d in 0..4 {
                            let inside = shape.contains(&(cy + DY[d], cx + DX[d]));
                            if let Some(e) = wall(y, x, d) {
                                if !inside {
                                    lits.push(e);
                                } else if d == 1 || d == 3 {
                                    lits.push(!e);
                                }
                            }
                        }
                    }
                    let v = solver.bool_var().expr();
                    for lit in &lits {
                        solver.add_expr(v.imp(lit.clone()));
                    }
                    solver.add_expr(any(lits.iter().map(|l| !l.clone())) | v.clone());
                    closed.insert((si, oy, ox), v);
                }
            }
        }
        for (si, shape) in shapes.iter().enumerate() {
            let mut ts: std::collections::BTreeSet<(i32, i32)> = std::collections::BTreeSet::new();
            for &(ay, ax) in shape {
                for d in 0..4 {
                    let out = (ay + DY[d], ax + DX[d]);
                    if shape.contains(&out) {
                        continue;
                    }
                    for &(by, bx) in shape {
                        ts.insert((out.0 - by, out.1 - bx));
                    }
                }
            }
            // a translate that overlaps the shape is not another city
            let ts: Vec<(i32, i32)> = ts
                .into_iter()
                .filter(|&(ty, tx)| {
                    !shape
                        .iter()
                        .any(|&(cy, cx)| shape.contains(&(cy + ty, cx + tx)))
                })
                .collect();
            for oy in 0..h as i32 {
                for ox in 0..w as i32 {
                    let Some(v) = closed.get(&(si, oy, ox)) else {
                        continue;
                    };
                    let twins: Vec<BoolExpr> = ts
                        .iter()
                        .filter_map(|&(ty, tx)| closed.get(&(si, oy + ty, ox + tx)).cloned())
                        .collect();
                    if twins.is_empty() {
                        solver.add_expr(!v.clone());
                    } else {
                        solver.add_expr(v.imp(any(twins)));
                    }
                }
            }
        }
        if std::env::var("SENDAI_INFO").is_ok() {
            eprintln!(
                "info: poly {} shapes up to {} cells, {} placements",
                shapes.len(),
                max_cells,
                closed.len()
            );
        }
    }

    if has_opt("sym") {
        // experimental: keep only the answers invariant under every symmetry of the problem.
        // A unique answer is invariant, so this finds it, but it does NOT prove uniqueness.
        let mut rid = vec![vec![0usize; w]; h];
        for (i, room) in rooms.iter().enumerate() {
            for &(y, x) in room {
                rid[y][x] = i;
            }
        }
        let edge = |a: (usize, usize), b: (usize, usize)| -> BoolExpr {
            if a.0 == b.0 {
                is_border.vertical.at((a.0, a.1.min(b.1))).expr()
            } else {
                is_border.horizontal.at((a.0.min(b.0), a.1)).expr()
            }
        };
        let mut used = 0;
        for s in 1..8usize {
            if s >= 4 && h != w {
                continue;
            }
            let map = |(y, x): (usize, usize)| -> (usize, usize) {
                let (y, x) = if s >= 4 { (x, y) } else { (y, x) };
                let y = if s & 1 != 0 { h - 1 - y } else { y };
                let x = if s & 2 != 0 { w - 1 - x } else { x };
                (y, x)
            };
            let mut ok = true;
            for (i, room) in rooms.iter().enumerate() {
                let (y0, x0) = map(room[0]);
                let j = rid[y0][x0];
                if rooms[j].len() != room.len() || clues[i] != clues[j] {
                    ok = false;
                    break;
                }
                for &c in room {
                    let (y1, x1) = map(c);
                    if rid[y1][x1] != j {
                        ok = false;
                        break;
                    }
                }
                if !ok {
                    break;
                }
            }
            let given = |a: (usize, usize), b: (usize, usize)| -> bool {
                if a.0 == b.0 {
                    borders.vertical[a.0][a.1.min(b.1)]
                } else {
                    borders.horizontal[a.0.min(b.0)][a.1]
                }
            };
            for y in 0..h {
                for x in 0..w {
                    if y + 1 < h && given((y, x), (y + 1, x)) != given(map((y, x)), map((y + 1, x)))
                    {
                        ok = false;
                    }
                    if x + 1 < w && given((y, x), (y, x + 1)) != given(map((y, x)), map((y, x + 1)))
                    {
                        ok = false;
                    }
                }
            }
            if !ok {
                continue;
            }
            used += 1;
            for y in 0..h {
                for x in 0..w {
                    if y + 1 < h {
                        solver.add_expr(
                            edge((y, x), (y + 1, x)).iff(edge(map((y, x)), map((y + 1, x)))),
                        );
                    }
                    if x + 1 < w {
                        solver.add_expr(
                            edge((y, x), (y, x + 1)).iff(edge(map((y, x)), map((y, x + 1)))),
                        );
                    }
                }
            }
        }
        eprintln!("sym: {used} symmetries");
    }

    if std::env::var("SENDAI_INFO").is_ok() {
        eprintln!(
            "info: model built at {:.1}s",
            BUILD_START.with(|t| t.elapsed().as_secs_f64())
        );
    }
    for known in std::env::var("SENDAI_EXCLUDE")
        .unwrap_or_default()
        .split(';')
        .filter(|s| !s.trim().is_empty())
    {
        // experimental: "H V" of a known answer ('1' wall, '0' open, anything else ignored).  Forbid it: some
        // listed border must differ.  Then "no answer" means every answer agrees with the listed borders.
        // Several patterns separated by ';' are all forbidden.
        let parts: Vec<Vec<Vec<char>>> = known
            .split_whitespace()
            .map(|p| p.split('/').map(|r| r.chars().collect()).collect())
            .collect();
        let mut differs = vec![];
        for y in 0..h {
            for x in 0..w {
                if y + 1 < h {
                    let e = is_border.horizontal.at((y, x)).expr();
                    match parts[0][y][x] {
                        '1' => differs.push(!e),
                        '0' => differs.push(e),
                        _ => (),
                    }
                }
                if x + 1 < w {
                    let e = is_border.vertical.at((y, x)).expr();
                    match parts[1][y][x] {
                        '1' => differs.push(!e),
                        '0' => differs.push(e),
                        _ => (),
                    }
                }
            }
        }
        solver.add_expr(any(differs));
    }
    if let Ok(known) = std::env::var("SENDAI_FIX") {
        // experimental: "H V" of a known answer ('1' wall, '0' open, anything else free).  Assert it.
        let parts: Vec<Vec<Vec<char>>> = known
            .split_whitespace()
            .map(|p| p.split('/').map(|r| r.chars().collect()).collect())
            .collect();
        for y in 0..h {
            for x in 0..w {
                if y + 1 < h {
                    let e = is_border.horizontal.at((y, x)).expr();
                    match parts[0][y][x] {
                        '1' => solver.add_expr(e),
                        '0' => solver.add_expr(!e),
                        _ => (),
                    }
                }
                if x + 1 < w {
                    let e = is_border.vertical.at((y, x)).expr();
                    match parts[1][y][x] {
                        '1' => solver.add_expr(e),
                        '0' => solver.add_expr(!e),
                        _ => (),
                    }
                }
            }
        }
    }
    if std::env::var("SENDAI_ONE").is_ok() {
        // experimental: stop at the first answer instead of looking for what all answers share
        return solver.solve().map(|m| {
            let found = m.get(&is_border);
            let wrap = |rows: Vec<Vec<bool>>| -> Vec<Vec<Option<bool>>> {
                rows.into_iter()
                    .map(|r| r.into_iter().map(Some).collect())
                    .collect()
            };
            graph::InnerGridEdges {
                horizontal: wrap(found.horizontal),
                vertical: wrap(found.vertical),
            }
        });
    }
    solver.irrefutable_facts().map(|f| f.get(&is_border))
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Border {
    Undecided,
    Wall,
    Connected,
}

const NO_GROUP: usize = !0;

struct GroupInfo {
    group_id: Grid<usize>,
    groups_flat: Vec<(usize, usize)>,
    groups_offset: Vec<usize>,
}

impl GroupInfo {
    fn new(group_id: Grid<usize>) -> GroupInfo {
        let height = group_id.height();
        let width = group_id.width();

        let mut group_size = vec![];
        for y in 0..height {
            for x in 0..width {
                if group_id[(y, x)] == NO_GROUP {
                    continue;
                }

                while group_size.len() <= group_id[(y, x)] {
                    group_size.push(0);
                }

                group_size[group_id[(y, x)]] += 1;
            }
        }

        let mut groups_offset = vec![0];
        for i in 0..group_size.len() {
            groups_offset.push(groups_offset[i] + group_size[i]);
        }

        let mut groups_flat = vec![(0, 0); groups_offset[group_size.len()]];
        let mut cur_pos = groups_offset.clone();

        for y in 0..height {
            for x in 0..width {
                let id = group_id[(y, x)];
                if id == NO_GROUP {
                    continue;
                }

                groups_flat[cur_pos[id]] = (y, x);
                cur_pos[id] += 1;
            }
        }

        GroupInfo {
            group_id,
            groups_flat,
            groups_offset,
        }
    }

    fn num_groups(&self) -> usize {
        self.groups_offset.len() - 1
    }
}

impl Index<usize> for GroupInfo {
    type Output = [(usize, usize)];

    fn index(&self, index: usize) -> &Self::Output {
        let start = self.groups_offset[index];
        let end = self.groups_offset[index + 1];
        &self.groups_flat[start..end]
    }
}

// Connectivity information of a puzzle board.
struct BoardInfo {
    units: GroupInfo,
    potential_units: GroupInfo,
}

struct BoardManager {
    height: usize,
    width: usize,
    decision_stack: Vec<usize>,

    // borders between horizontally adjacent cells
    horizontal_borders: Grid<Border>,

    // borders between vertically adjacent cells
    vertical_borders: Grid<Border>,
}

impl BoardManager {
    pub fn new(height: usize, width: usize) -> BoardManager {
        BoardManager {
            height,
            width,
            decision_stack: vec![],
            horizontal_borders: Grid::new(height, width - 1, Border::Undecided),
            vertical_borders: Grid::new(height - 1, width, Border::Undecided),
        }
    }

    fn horizontal_idx(&self, y: usize, x: usize) -> usize {
        y * (self.width - 1) + x
    }

    fn vertical_idx(&self, y: usize, x: usize) -> usize {
        self.height * (self.width - 1) + y * self.width + x
    }

    fn idx_to_border(&self, idx: usize) -> (bool, usize, usize) {
        if idx >= self.height * (self.width - 1) {
            let idx = idx - self.height * (self.width - 1);
            let y = idx / self.width;
            let x = idx % self.width;
            (true, y, x)
        } else {
            let y = idx / (self.width - 1);
            let x = idx % (self.width - 1);
            (false, y, x)
        }
    }

    pub fn decide(&mut self, idx: usize, value: bool) {
        let (is_vertical, y, x) = self.idx_to_border(idx);

        if is_vertical {
            assert_eq!(self.vertical_borders[(y, x)], Border::Undecided);
            self.vertical_borders[(y, x)] = if value {
                Border::Wall
            } else {
                Border::Connected
            };
        } else {
            assert_eq!(self.horizontal_borders[(y, x)], Border::Undecided);
            self.horizontal_borders[(y, x)] = if value {
                Border::Wall
            } else {
                Border::Connected
            };
        }

        self.decision_stack.push(idx);
    }

    pub fn undo(&mut self) {
        assert!(!self.decision_stack.is_empty());
        let top = self.decision_stack.pop().unwrap();
        let (is_vertical, y, x) = self.idx_to_border(top);

        if is_vertical {
            assert_ne!(self.vertical_borders[(y, x)], Border::Undecided);
            self.vertical_borders[(y, x)] = Border::Undecided;
        } else {
            assert_ne!(self.horizontal_borders[(y, x)], Border::Undecided);
            self.horizontal_borders[(y, x)] = Border::Undecided;
        }
    }

    pub fn reason_for_unit_and_its_boundary(
        &self,
        info: &BoardInfo,
        unit_id: usize,
    ) -> Vec<(usize, bool)> {
        let mut ret = vec![];
        // "treereason": a spanning tree of the unit is enough to say that it is one unit
        let tree = has_opt("treereason");
        if tree {
            let mut seen = std::collections::BTreeSet::new();
            let first = info.units[unit_id][0];
            seen.insert(first);
            let mut stack = vec![first];
            while let Some((y, x)) = stack.pop() {
                if y > 0
                    && self.vertical_borders[(y - 1, x)] == Border::Connected
                    && seen.insert((y - 1, x))
                {
                    ret.push((self.vertical_idx(y - 1, x), false));
                    stack.push((y - 1, x));
                }
                if y < self.height - 1
                    && self.vertical_borders[(y, x)] == Border::Connected
                    && seen.insert((y + 1, x))
                {
                    ret.push((self.vertical_idx(y, x), false));
                    stack.push((y + 1, x));
                }
                if x > 0
                    && self.horizontal_borders[(y, x - 1)] == Border::Connected
                    && seen.insert((y, x - 1))
                {
                    ret.push((self.horizontal_idx(y, x - 1), false));
                    stack.push((y, x - 1));
                }
                if x < self.width - 1
                    && self.horizontal_borders[(y, x)] == Border::Connected
                    && seen.insert((y, x + 1))
                {
                    ret.push((self.horizontal_idx(y, x), false));
                    stack.push((y, x + 1));
                }
            }
        }

        for &(y, x) in &info.units[unit_id] {
            if !tree
                && y < self.height - 1
                && info.units.group_id[(y + 1, x)] == unit_id
                && self.vertical_borders[(y, x)] == Border::Connected
            {
                ret.push((self.vertical_idx(y, x), false));
            }
            if !tree
                && x < self.width - 1
                && info.units.group_id[(y, x + 1)] == unit_id
                && self.horizontal_borders[(y, x)] == Border::Connected
            {
                ret.push((self.horizontal_idx(y, x), false));
            }
            if y > 0 && self.vertical_borders[(y - 1, x)] == Border::Wall {
                ret.push((self.vertical_idx(y - 1, x), true));
            }
            if x > 0 && self.horizontal_borders[(y, x - 1)] == Border::Wall {
                ret.push((self.horizontal_idx(y, x - 1), true));
            }
            if y < self.height - 1 && self.vertical_borders[(y, x)] == Border::Wall {
                ret.push((self.vertical_idx(y, x), true));
            }
            if x < self.width - 1 && self.horizontal_borders[(y, x)] == Border::Wall {
                ret.push((self.horizontal_idx(y, x), true));
            }
        }

        ret
    }

    pub fn reason_for_potential_unit_boundary(
        &self,
        info: &BoardInfo,
        unit_id: usize,
    ) -> Vec<(usize, bool)> {
        let mut ret = vec![];

        for &(y, x) in &info.potential_units[unit_id] {
            if y > 0
                && info.potential_units.group_id[(y - 1, x)] != unit_id
                && self.vertical_borders[(y - 1, x)] == Border::Wall
            {
                ret.push((self.vertical_idx(y - 1, x), true));
            }
            if y < self.height - 1
                && info.potential_units.group_id[(y + 1, x)] != unit_id
                && self.vertical_borders[(y, x)] == Border::Wall
            {
                ret.push((self.vertical_idx(y, x), true));
            }
            if x > 0
                && info.potential_units.group_id[(y, x - 1)] != unit_id
                && self.horizontal_borders[(y, x - 1)] == Border::Wall
            {
                ret.push((self.horizontal_idx(y, x - 1), true));
            }
            if x < self.width - 1
                && info.potential_units.group_id[(y, x + 1)] != unit_id
                && self.horizontal_borders[(y, x)] == Border::Wall
            {
                ret.push((self.horizontal_idx(y, x), true));
            }
        }

        ret
    }

    pub fn reason_for_path(
        &self,
        y1: usize,
        x1: usize,
        y2: usize,
        x2: usize,
    ) -> Vec<(usize, bool)> {
        let mut bfs: Grid<Option<(usize, usize)>> = Grid::new(self.height, self.width, None);
        bfs[(y1, x1)] = Some((y1, x1));

        let mut qu = std::collections::VecDeque::<(usize, usize)>::new();
        qu.push_back((y1, x1));
        while let Some((y, x)) = qu.pop_front() {
            if y == y2 && x == x2 {
                break;
            }

            if y > 0
                && self.vertical_borders[(y - 1, x)] == Border::Connected
                && bfs[(y - 1, x)].is_none()
            {
                bfs[(y - 1, x)] = Some((y, x));
                qu.push_back((y - 1, x));
            }
            if y < self.height - 1
                && self.vertical_borders[(y, x)] == Border::Connected
                && bfs[(y + 1, x)].is_none()
            {
                bfs[(y + 1, x)] = Some((y, x));
                qu.push_back((y + 1, x));
            }
            if x > 0
                && self.horizontal_borders[(y, x - 1)] == Border::Connected
                && bfs[(y, x - 1)].is_none()
            {
                bfs[(y, x - 1)] = Some((y, x));
                qu.push_back((y, x - 1));
            }
            if x < self.width - 1
                && self.horizontal_borders[(y, x)] == Border::Connected
                && bfs[(y, x + 1)].is_none()
            {
                bfs[(y, x + 1)] = Some((y, x));
                qu.push_back((y, x + 1));
            }
        }

        assert!(bfs[(y2, x2)].is_some());

        let mut ret = vec![];
        let mut y = y2;
        let mut x = x2;

        while !(y == y1 && x == x1) {
            let (yf, xf) = bfs[(y, x)].unwrap();

            if y == yf {
                ret.push((self.horizontal_idx(y, x.min(xf)), false));
            } else {
                ret.push((self.vertical_idx(y.min(yf), x), false));
            }

            y = yf;
            x = xf;
        }

        ret
    }

    pub fn compute_board_info(&self) -> BoardInfo {
        BoardInfo {
            units: self.compute_connected_components(false),
            potential_units: self.compute_connected_components(true),
        }
    }

    pub fn compute_connected_components(&self, is_potential: bool) -> GroupInfo {
        let mut group_id = Grid::new(self.height, self.width, NO_GROUP);
        let mut stack = vec![];
        let mut last_id = 0;

        for y in 0..self.height {
            for x in 0..self.width {
                if group_id[(y, x)] != NO_GROUP {
                    continue;
                }

                assert!(stack.is_empty());

                group_id[(y, x)] = last_id;
                stack.push((y, x));

                while let Some((y, x)) = stack.pop() {
                    let mut traverse = |y2: usize, x2: usize, border: Border| {
                        if border == Border::Connected
                            || (is_potential && border == Border::Undecided)
                        {
                            if group_id[(y2, x2)] == NO_GROUP {
                                group_id[(y2, x2)] = last_id;
                                stack.push((y2, x2));
                            }
                        }
                    };

                    if y > 0 {
                        traverse(y - 1, x, self.vertical_borders[(y - 1, x)]);
                    }
                    if y < self.height - 1 {
                        traverse(y + 1, x, self.vertical_borders[(y, x)]);
                    }
                    if x > 0 {
                        traverse(y, x - 1, self.horizontal_borders[(y, x - 1)]);
                    }
                    if x < self.width - 1 {
                        traverse(y, x + 1, self.horizontal_borders[(y, x)]);
                    }
                }

                last_id += 1;
            }
        }

        GroupInfo::new(group_id)
    }
}

struct SendaiShapeConstraint {
    board: BoardManager,
    witness: Vec<(i32, i32)>,
    use_closed: bool,
    use_lite: bool,
    // "incr": only the units touched since the last successful check are examined again.
    use_incr: bool,
    // also run the full check and compare (for testing `incr`)
    incr_check: bool,
    closed_only: bool,
    // cells whose unit has to be examined again
    dirty: Vec<u32>,
    is_dirty: Vec<bool>,
    // claims[c]: first cells of the closed units whose accepted twin covers the cell c
    claims: Vec<Vec<u32>>,
    mark: Vec<u32>,
    unit_of: Vec<u32>,
    stamp: u32,
}

impl SendaiShapeConstraint {
    fn new(h: usize, w: usize) -> SendaiShapeConstraint {
        SendaiShapeConstraint {
            board: BoardManager::new(h, w),
            witness: if has_opt("witness") {
                vec![(-1, -1); h * w]
            } else {
                vec![]
            },
            use_closed: has_opt("closed"),
            use_lite: has_opt("lite"),
            use_incr: has_opt("closed")
                && has_opt("lite")
                && has_opt("incr")
                && !has_opt("slowcheck"),
            incr_check: has_opt("incrcheck"),
            closed_only: has_opt("closed") && has_opt("lite") && !has_opt("slowcheck"),
            dirty: (0..(h * w) as u32).collect(),
            is_dirty: vec![true; h * w],
            claims: vec![vec![]; h * w],
            mark: vec![0; h * w],
            unit_of: vec![0; h * w],
            stamp: 0,
        }
    }

    fn touch(&mut self, cell: usize) {
        if !self.is_dirty[cell] {
            self.is_dirty[cell] = true;
            self.dirty.push(cell as u32);
        }
    }

    // the two cells of a border
    fn border_cells(&self, index: usize) -> (usize, usize) {
        let (is_vertical, y, x) = self.board.idx_to_border(index);
        let w = self.board.width;
        if is_vertical {
            (y * w + x, (y + 1) * w + x)
        } else {
            (y * w + x, y * w + x + 1)
        }
    }
}

impl SimpleCustomConstraint for SendaiShapeConstraint {
    fn lazy_propagation(&self) -> bool {
        true
    }

    fn initialize_sat(&mut self, num_inputs: usize) {
        assert_eq!(
            num_inputs,
            self.board.height * (self.board.width - 1) + (self.board.height - 1) * self.board.width
        );
    }

    fn notify(&mut self, index: usize, value: bool) {
        self.board.decide(index, value);
        if self.use_incr {
            let (p, q) = self.border_cells(index);
            for c in [p, q] {
                self.touch(c);
                // a twin that covers the cell may not fit any more
                let keys = std::mem::take(&mut self.claims[c]);
                for key in keys {
                    self.touch(key as usize);
                }
            }
        }
    }

    fn undo(&mut self) {
        if self.use_incr {
            let index = *self.board.decision_stack.last().unwrap();
            let (p, q) = self.border_cells(index);
            self.touch(p);
            self.touch(q);
        }
        self.board.undo();
    }

    fn find_inconsistency(&mut self) -> Option<Vec<(usize, bool)>> {
        stat(0);
        let t0 = std::time::Instant::now();
        let ret = if self.use_incr {
            let ret = self.find_inconsistency_incr();
            if self.incr_check {
                let full = self.find_inconsistency_impl();
                assert_eq!(
                    ret, full,
                    "incr: the incremental check differs from the full check"
                );
            }
            ret
        } else {
            self.find_inconsistency_impl()
        };
        STAT[8].fetch_add(
            t0.elapsed().as_nanos() as u64,
            std::sync::atomic::Ordering::Relaxed,
        );
        if ret.is_some() {
            stat(1);
        }
        ret
    }
}

impl SendaiShapeConstraint {
    /// The check of `closed` + `lite`, but only for the units that may have changed: the units of the
    /// cells whose borders were decided or undone since the last successful check, and the closed
    /// units whose accepted twin covers such a cell.  Returns exactly what the full check returns.
    fn find_inconsistency_incr(&mut self) -> Option<Vec<(usize, bool)>> {
        if self.dirty.is_empty() {
            return None;
        }
        let height = self.board.height;
        let width = self.board.width;
        let hi = height as i32;
        let wi = width as i32;
        self.stamp += 1;
        let stamp = self.stamp;

        // the units of the dirty cells
        let mut units: Vec<Vec<(usize, usize)>> = vec![];
        let mut stack = vec![];
        for di in 0..self.dirty.len() {
            let c = self.dirty[di] as usize;
            if self.mark[c] == stamp {
                continue;
            }
            let id = units.len() as u32;
            let mut cells = vec![];
            self.mark[c] = stamp;
            self.unit_of[c] = id;
            stack.push((c / width, c % width));
            while let Some((y, x)) = stack.pop() {
                cells.push((y, x));
                let mut go = |y2: usize, x2: usize, border: Border| {
                    let c2 = y2 * width + x2;
                    if border == Border::Connected && self.mark[c2] != stamp {
                        self.mark[c2] = stamp;
                        self.unit_of[c2] = id;
                        stack.push((y2, x2));
                    }
                };
                if y > 0 {
                    go(y - 1, x, self.board.vertical_borders[(y - 1, x)]);
                }
                if y < height - 1 {
                    go(y + 1, x, self.board.vertical_borders[(y, x)]);
                }
                if x > 0 {
                    go(y, x - 1, self.board.horizontal_borders[(y, x - 1)]);
                }
                if x < width - 1 {
                    go(y, x + 1, self.board.horizontal_borders[(y, x)]);
                }
            }
            cells.sort();
            units.push(cells);
        }
        let unit_at = |s: &Self, y: usize, x: usize| -> u32 {
            let c = y * width + x;
            if s.mark[c] == stamp {
                s.unit_of[c]
            } else {
                !0
            }
        };

        // no extra wall (the first one in the order of the full check)
        let mut extra: Option<(usize, usize, bool)> = None;
        for (i, cells) in units.iter().enumerate() {
            for &(y, x) in cells {
                if y < height - 1
                    && self.board.vertical_borders[(y, x)] == Border::Wall
                    && unit_at(self, y + 1, x) == i as u32
                {
                    let cand = (y, x, false);
                    if extra.map_or(true, |e| cand < e) {
                        extra = Some(cand);
                    }
                }
                if x < width - 1
                    && self.board.horizontal_borders[(y, x)] == Border::Wall
                    && unit_at(self, y, x + 1) == i as u32
                {
                    let cand = (y, x, true);
                    if extra.map_or(true, |e| cand < e) {
                        extra = Some(cand);
                    }
                }
            }
        }
        if let Some((y, x, horizontal)) = extra {
            if horizontal {
                let mut ret = self.board.reason_for_path(y, x, y, x + 1);
                ret.push((self.board.horizontal_idx(y, x), true));
                return Some(ret);
            } else {
                let mut ret = self.board.reason_for_path(y, x, y + 1, x);
                ret.push((self.board.vertical_idx(y, x), true));
                return Some(ret);
            }
        }

        let mut order: Vec<usize> = (0..units.len()).collect();
        order.sort_by_key(|&i| units[i][0]);
        for &i in &order {
            let unit = &units[i];
            let iu = i as u32;
            let mut cells = vec![];
            let mut connections = vec![];
            let mut disconnections = vec![];
            let mut open = false;
            for &(y, x) in unit {
                cells.push((y as i32, x as i32));
                if y < height - 1 && unit_at(self, y + 1, x) == iu {
                    connections.push((y as i32 * 2 + 1, x as i32 * 2));
                }
                if x < width - 1 && unit_at(self, y, x + 1) == iu {
                    connections.push((y as i32 * 2, x as i32 * 2 + 1));
                }
                if y == 0 || self.board.vertical_borders[(y - 1, x)] == Border::Wall {
                    disconnections.push((y as i32 * 2 - 1, x as i32 * 2));
                } else if unit_at(self, y - 1, x) != iu {
                    open = true;
                }
                if y == height - 1 || self.board.vertical_borders[(y, x)] == Border::Wall {
                    disconnections.push((y as i32 * 2 + 1, x as i32 * 2));
                } else if unit_at(self, y + 1, x) != iu {
                    open = true;
                }
                if x == 0 || self.board.horizontal_borders[(y, x - 1)] == Border::Wall {
                    disconnections.push((y as i32 * 2, x as i32 * 2 - 1));
                } else if unit_at(self, y, x - 1) != iu {
                    open = true;
                }
                if x == width - 1 || self.board.horizontal_borders[(y, x)] == Border::Wall {
                    disconnections.push((y as i32 * 2, x as i32 * 2 + 1));
                } else if unit_at(self, y, x + 1) != iu {
                    open = true;
                }
                if open {
                    break;
                }
            }
            if open {
                continue;
            }
            stat(6);
            let in_unit = |s: &Self, y: i32, x: i32| {
                0 <= y && y < hi && 0 <= x && x < wi && unit_at(s, y as usize, x as usize) == iu
            };
            let mut outer = vec![];
            for &(y, x) in &cells {
                for (dy, dx) in [(-1, 0), (1, 0), (0, -1), (0, 1)] {
                    if !in_unit(self, y + dy, x + dx)
                        && 0 <= y + dy
                        && y + dy < hi
                        && 0 <= x + dx
                        && x + dx < wi
                    {
                        outer.push((y + dy, x + dx));
                    }
                }
            }
            let test = |s: &Self, ty: i32, tx: i32| -> Option<Option<(usize, bool)>> {
                for &(cy, cx) in &cells {
                    let (y2, x2) = (cy + ty, cx + tx);
                    if y2 < 0 || y2 >= hi || x2 < 0 || x2 >= wi || in_unit(s, y2, x2) {
                        return Some(None);
                    }
                }
                for (list, bad) in [
                    (&connections, Border::Wall),
                    (&disconnections, Border::Connected),
                ] {
                    for &(dy, dx) in list.iter() {
                        let (y2, x2) = (dy + ty * 2, dx + tx * 2);
                        if y2 < 0 || y2 >= hi * 2 - 1 || x2 < 0 || x2 >= wi * 2 - 1 {
                            continue;
                        }
                        let (yy, xx) = ((y2 / 2) as usize, (x2 / 2) as usize);
                        if y2 % 2 == 1 {
                            if s.board.vertical_borders[(yy, xx)] == bad {
                                return Some(Some((
                                    s.board.vertical_idx(yy, xx),
                                    bad == Border::Wall,
                                )));
                            }
                        } else if s.board.horizontal_borders[(yy, xx)] == bad {
                            return Some(Some((
                                s.board.horizontal_idx(yy, xx),
                                bad == Border::Wall,
                            )));
                        }
                    }
                }
                None
            };
            let key = cells[0].0 as usize * width + cells[0].1 as usize;
            let mut found = None;
            if !self.witness.is_empty() && self.witness[key] != (-1, -1) {
                let (ty, tx) = (
                    self.witness[key].0 - cells[0].0,
                    self.witness[key].1 - cells[0].1,
                );
                let touches = outer
                    .iter()
                    .any(|&(oy, ox)| in_unit(self, oy - ty, ox - tx));
                if touches && test(self, ty, tx).is_none() {
                    found = Some((ty, tx));
                }
            }
            let mut reason = vec![];
            if found.is_none() {
                let mut ts = std::collections::BTreeSet::new();
                for &(oy, ox) in &outer {
                    for &(cy, cx) in &cells {
                        ts.insert((oy - cy, ox - cx));
                    }
                }
                for &(ty, tx) in &ts {
                    match test(self, ty, tx) {
                        None => {
                            found = Some((ty, tx));
                            break;
                        }
                        Some(Some(lit)) => reason.push(lit),
                        Some(None) => (),
                    }
                }
            }
            match found {
                Some((ty, tx)) => {
                    if !self.witness.is_empty() {
                        self.witness[key] = (cells[0].0 + ty, cells[0].1 + tx);
                    }
                    for &(cy, cx) in &cells {
                        let c2 = (cy + ty) as usize * width + (cx + tx) as usize;
                        if !self.claims[c2].contains(&(key as u32)) {
                            self.claims[c2].push(key as u32);
                        }
                    }
                }
                None => {
                    stat(7);
                    let bucket = match cells.len() {
                        1..=4 => cells.len() - 1,
                        5..=8 => 4,
                        9..=16 => 5,
                        17..=32 => 6,
                        _ => 7,
                    };
                    CLOSED_HIST[bucket].fetch_add(1, std::sync::atomic::Ordering::Relaxed);
                    for &(y, x) in unit {
                        if y < height - 1
                            && self.board.vertical_borders[(y, x)] == Border::Connected
                        {
                            reason.push((self.board.vertical_idx(y, x), false));
                        }
                        if x < width - 1
                            && self.board.horizontal_borders[(y, x)] == Border::Connected
                        {
                            reason.push((self.board.horizontal_idx(y, x), false));
                        }
                        if y > 0 && self.board.vertical_borders[(y - 1, x)] == Border::Wall {
                            reason.push((self.board.vertical_idx(y - 1, x), true));
                        }
                        if x > 0 && self.board.horizontal_borders[(y, x - 1)] == Border::Wall {
                            reason.push((self.board.horizontal_idx(y, x - 1), true));
                        }
                        if y < height - 1 && self.board.vertical_borders[(y, x)] == Border::Wall {
                            reason.push((self.board.vertical_idx(y, x), true));
                        }
                        if x < width - 1 && self.board.horizontal_borders[(y, x)] == Border::Wall {
                            reason.push((self.board.horizontal_idx(y, x), true));
                        }
                    }
                    reason.sort();
                    reason.dedup();
                    return Some(reason);
                }
            }
        }

        for &c in &self.dirty {
            self.is_dirty[c as usize] = false;
        }
        self.dirty.clear();
        None
    }

    fn find_inconsistency_impl(&mut self) -> Option<Vec<(usize, bool)>> {
        let height = self.board.height;
        let width = self.board.width;
        // with `closed` and `lite` only the closed units are examined, and they never need the potential units
        let closed_only = self.closed_only;
        let info = if closed_only {
            BoardInfo {
                units: self.board.compute_connected_components(false),
                potential_units: GroupInfo::new(Grid::new(height, width, NO_GROUP)),
            }
        } else {
            self.board.compute_board_info()
        };

        // no extra wall
        for y in 0..height {
            for x in 0..width {
                if y < height - 1
                    && self.board.vertical_borders[(y, x)] == Border::Wall
                    && info.units.group_id[(y, x)] == info.units.group_id[(y + 1, x)]
                {
                    let mut ret = self.board.reason_for_path(y, x, y + 1, x);
                    ret.push((self.board.vertical_idx(y, x), true));
                    return Some(ret);
                }
                if x < width - 1
                    && self.board.horizontal_borders[(y, x)] == Border::Wall
                    && info.units.group_id[(y, x)] == info.units.group_id[(y, x + 1)]
                {
                    let mut ret = self.board.reason_for_path(y, x, y, x + 1);
                    ret.push((self.board.horizontal_idx(y, x), true));
                    return Some(ret);
                }
            }
        }

        // For each unit, we must find the same shape in adjacent potential units (or the same potential unit)
        let mut adjacent_potential_units_flat = vec![];
        for y in 0..(if self.use_lite { 0 } else { height }) {
            for x in 0..width {
                if y < height - 1 && self.board.vertical_borders[(y, x)] == Border::Wall {
                    let i = info.potential_units.group_id[(y, x)];
                    let j = info.potential_units.group_id[(y + 1, x)];
                    adjacent_potential_units_flat.push((i, j));
                    adjacent_potential_units_flat.push((j, i));
                }
                if x < width - 1 && self.board.horizontal_borders[(y, x)] == Border::Wall {
                    let i = info.potential_units.group_id[(y, x)];
                    let j = info.potential_units.group_id[(y, x + 1)];
                    adjacent_potential_units_flat.push((i, j));
                    adjacent_potential_units_flat.push((j, i));
                }
            }
        }
        for i in 0..info.potential_units.num_groups() {
            adjacent_potential_units_flat.push((i, i));
        }

        adjacent_potential_units_flat.sort();
        adjacent_potential_units_flat.dedup();

        for i in 0..info.units.num_groups() {
            if closed_only {
                // skip the units that still have an open side before building anything for them
                let open = info.units[i].iter().any(|&(y, x)| {
                    (y > 0
                        && info.units.group_id[(y - 1, x)] != i
                        && self.board.vertical_borders[(y - 1, x)] != Border::Wall)
                        || (y < height - 1
                            && info.units.group_id[(y + 1, x)] != i
                            && self.board.vertical_borders[(y, x)] != Border::Wall)
                        || (x > 0
                            && info.units.group_id[(y, x - 1)] != i
                            && self.board.horizontal_borders[(y, x - 1)] != Border::Wall)
                        || (x < width - 1
                            && info.units.group_id[(y, x + 1)] != i
                            && self.board.horizontal_borders[(y, x)] != Border::Wall)
                });
                if open {
                    continue;
                }
            }
            let mut cells = vec![];
            let mut connections = vec![];
            let mut disconnections = vec![];

            for &(y, x) in &info.units[i] {
                cells.push((y as i32, x as i32));

                if y < height - 1 && info.units.group_id[(y + 1, x)] == i {
                    connections.push((y as i32 * 2 + 1, x as i32 * 2));
                }
                if x < width - 1 && info.units.group_id[(y, x + 1)] == i {
                    connections.push((y as i32 * 2, x as i32 * 2 + 1));
                }

                if y == 0 || self.board.vertical_borders[(y - 1, x)] == Border::Wall {
                    disconnections.push((y as i32 * 2 - 1, x as i32 * 2));
                }
                if y == height - 1 || self.board.vertical_borders[(y, x)] == Border::Wall {
                    disconnections.push((y as i32 * 2 + 1, x as i32 * 2));
                }
                if x == 0 || self.board.horizontal_borders[(y, x - 1)] == Border::Wall {
                    disconnections.push((y as i32 * 2, x as i32 * 2 - 1));
                }
                if x == width - 1 || self.board.horizontal_borders[(y, x)] == Border::Wall {
                    disconnections.push((y as i32 * 2, x as i32 * 2 + 1));
                }
            }

            if self.use_closed {
                // a closed unit is a complete city: its twin must be an adjacent translate of it.
                let hi = height as i32;
                let wi = width as i32;
                let in_unit = |y: i32, x: i32| {
                    0 <= y
                        && y < hi
                        && 0 <= x
                        && x < wi
                        && info.units.group_id[(y as usize, x as usize)] == i
                };
                let mut same = 0;
                let mut outer = vec![];
                for &(y, x) in &cells {
                    for (dy, dx) in [(-1, 0), (1, 0), (0, -1), (0, 1)] {
                        if in_unit(y + dy, x + dx) {
                            same += 1;
                        } else if 0 <= y + dy && y + dy < hi && 0 <= x + dx && x + dx < wi {
                            outer.push((y + dy, x + dx));
                        }
                    }
                }
                if same + disconnections.len() == 4 * cells.len() {
                    stat(6);
                    // returns None if the unit translated by (ty, tx) is consistent, or the edge that refutes it
                    // (Some(None): out of the board or overlapping, no edge needed)
                    let test = |ty: i32, tx: i32| -> Option<Option<(usize, bool)>> {
                        for &(cy, cx) in &cells {
                            let (y2, x2) = (cy + ty, cx + tx);
                            if y2 < 0 || y2 >= hi || x2 < 0 || x2 >= wi || in_unit(y2, x2) {
                                return Some(None);
                            }
                        }
                        for (list, bad) in [
                            (&connections, Border::Wall),
                            (&disconnections, Border::Connected),
                        ] {
                            for &(dy, dx) in list.iter() {
                                let (y2, x2) = (dy + ty * 2, dx + tx * 2);
                                if y2 < 0 || y2 >= hi * 2 - 1 || x2 < 0 || x2 >= wi * 2 - 1 {
                                    continue;
                                }
                                let (yy, xx) = ((y2 / 2) as usize, (x2 / 2) as usize);
                                if y2 % 2 == 1 {
                                    if self.board.vertical_borders[(yy, xx)] == bad {
                                        return Some(Some((
                                            self.board.vertical_idx(yy, xx),
                                            bad == Border::Wall,
                                        )));
                                    }
                                } else if self.board.horizontal_borders[(yy, xx)] == bad {
                                    return Some(Some((
                                        self.board.horizontal_idx(yy, xx),
                                        bad == Border::Wall,
                                    )));
                                }
                            }
                        }
                        None
                    };
                    let key = cells[0].0 as usize * width + cells[0].1 as usize;
                    let mut found = false;
                    if !self.witness.is_empty() && self.witness[key] != (-1, -1) {
                        let (ty, tx) = (
                            self.witness[key].0 - cells[0].0,
                            self.witness[key].1 - cells[0].1,
                        );
                        // the cached twin must touch the unit
                        let touches = outer.iter().any(|&(oy, ox)| in_unit(oy - ty, ox - tx));
                        if touches && test(ty, tx).is_none() {
                            found = true;
                        }
                    }
                    if !found {
                        let mut ts = std::collections::BTreeSet::new();
                        for &(oy, ox) in &outer {
                            for &(cy, cx) in &cells {
                                ts.insert((oy - cy, ox - cx));
                            }
                        }
                        let mut reason = vec![];
                        for &(ty, tx) in &ts {
                            match test(ty, tx) {
                                None => {
                                    found = true;
                                    if !self.witness.is_empty() {
                                        self.witness[key] = (cells[0].0 + ty, cells[0].1 + tx);
                                    }
                                    break;
                                }
                                Some(Some(lit)) => reason.push(lit),
                                Some(None) => (),
                            }
                        }
                        if !found {
                            stat(7);
                            let bucket = match cells.len() {
                                1..=4 => cells.len() - 1,
                                5..=8 => 4,
                                9..=16 => 5,
                                17..=32 => 6,
                                _ => 7,
                            };
                            CLOSED_HIST[bucket].fetch_add(1, std::sync::atomic::Ordering::Relaxed);
                            reason.extend(self.board.reason_for_unit_and_its_boundary(&info, i));
                            reason.sort();
                            reason.dedup();
                            return Some(reason);
                        }
                    }
                    continue;
                }
                if self.use_lite {
                    // not closed yet: the twin clauses do the pruning, the closed check decides at the end
                    continue;
                }
            }

            let mut reason = vec![];
            let mut isok = false;

            let key = cells[0].0 as usize * width + cells[0].1 as usize;
            let cached = if self.witness.is_empty() {
                (-1, -1)
            } else {
                self.witness[key]
            };
            let cands = std::iter::once(cached)
                .chain((0..(height as i32)).flat_map(|y| (0..(width as i32)).map(move |x| (y, x))));
            {
                'inner: for (y, x) in cands {
                    let mut has_adj_potential_unit = false;
                    for &(dy, dx) in &cells {
                        let y2 = y - cells[0].0 + dy;
                        let x2 = x - cells[0].1 + dx;
                        if y2 < 0 || y2 >= height as i32 || x2 < 0 || x2 >= width as i32 {
                            continue 'inner;
                        }
                        if info.units.group_id[(y2 as usize, x2 as usize)] == i {
                            continue 'inner;
                        }

                        if adjacent_potential_units_flat
                            .binary_search(&(
                                info.potential_units.group_id
                                    [(cells[0].0 as usize, cells[0].1 as usize)],
                                info.potential_units.group_id[(y2 as usize, x2 as usize)],
                            ))
                            .is_ok()
                        {
                            has_adj_potential_unit = true;
                        }
                    }
                    if !has_adj_potential_unit {
                        continue;
                    }

                    for &(dy, dx) in &connections {
                        let y2 = y * 2 - cells[0].0 * 2 + dy;
                        let x2 = x * 2 - cells[0].1 * 2 + dx;

                        if y2 < 0
                            || y2 >= (height as i32) * 2 - 1
                            || x2 < 0
                            || x2 >= (width as i32) * 2 - 1
                        {
                            continue 'inner;
                        }

                        if y2 % 2 == 1 {
                            if self.board.vertical_borders[((y2 / 2) as usize, (x2 / 2) as usize)]
                                == Border::Wall
                            {
                                reason.push((
                                    self.board
                                        .vertical_idx((y2 / 2) as usize, (x2 / 2) as usize),
                                    true,
                                ));
                                continue 'inner;
                            }
                        } else {
                            if self.board.horizontal_borders[((y2 / 2) as usize, (x2 / 2) as usize)]
                                == Border::Wall
                            {
                                reason.push((
                                    self.board
                                        .horizontal_idx((y2 / 2) as usize, (x2 / 2) as usize),
                                    true,
                                ));
                                continue 'inner;
                            }
                        }
                    }
                    for &(dy, dx) in &disconnections {
                        let y2 = y * 2 - cells[0].0 * 2 + dy;
                        let x2 = x * 2 - cells[0].1 * 2 + dx;

                        if y2 < 0
                            || y2 >= (height as i32) * 2 - 1
                            || x2 < 0
                            || x2 >= (width as i32) * 2 - 1
                        {
                            continue;
                        }

                        if y2 % 2 == 1 {
                            if self.board.vertical_borders[((y2 / 2) as usize, (x2 / 2) as usize)]
                                == Border::Connected
                            {
                                reason.push((
                                    self.board
                                        .vertical_idx((y2 / 2) as usize, (x2 / 2) as usize),
                                    false,
                                ));
                                continue 'inner;
                            }
                        } else {
                            if self.board.horizontal_borders[((y2 / 2) as usize, (x2 / 2) as usize)]
                                == Border::Connected
                            {
                                reason.push((
                                    self.board
                                        .horizontal_idx((y2 / 2) as usize, (x2 / 2) as usize),
                                    false,
                                ));
                                continue 'inner;
                            }
                        }
                    }

                    isok = true;
                    if !self.witness.is_empty() {
                        self.witness[key] = (y, x);
                    }
                    break 'inner;
                }
            }

            if !isok {
                reason.extend(self.board.reason_for_unit_and_its_boundary(&info, i));

                let p_unit =
                    info.potential_units.group_id[(cells[0].0 as usize, cells[0].1 as usize)];
                for &(i2, j2) in &adjacent_potential_units_flat {
                    if i2 == p_unit {
                        reason.extend(self.board.reason_for_potential_unit_boundary(&info, j2));
                    }
                }

                // visualize reason
                let mut vis = vec![vec![' '; width * 2 - 1]; height * 2 - 1];
                for &(idx, val) in &reason {
                    let (is_vertical, y, x) = self.board.idx_to_border(idx);
                    if is_vertical {
                        vis[y * 2 + 1][x * 2] = if val { '-' } else { 'x' };
                    } else {
                        vis[y * 2][x * 2 + 1] = if val { '|' } else { 'x' };
                    }
                }
                for y in 0..(height - 1) {
                    for x in 0..(width - 1) {
                        vis[y * 2 + 1][x * 2 + 1] = '+';
                    }
                }

                reason.sort();
                reason.dedup();
                return Some(reason);
            }
        }

        None
    }
}

struct CityCountConstraint {
    num_vertices: usize,
    edges: Vec<(usize, usize)>,
    city_count: usize,
    decision_stack: Vec<usize>,
    adj: Vec<Vec<(usize, usize)>>, // adjacency list: (neighbor_vertex, edge_index)
    borders: Vec<Border>,
    use_forest: bool,
    use_cut: bool,
}

impl CityCountConstraint {
    pub fn new(
        num_vertices: usize,
        edges: Vec<(usize, usize)>,
        city_count: usize,
    ) -> CityCountConstraint {
        let mut adj = vec![vec![]; num_vertices];
        for (i, &(u, v)) in edges.iter().enumerate() {
            adj[u].push((v, i));
            adj[v].push((u, i));
        }
        let num_edges = edges.len();

        CityCountConstraint {
            num_vertices,
            edges,
            city_count,
            decision_stack: vec![],
            adj,
            borders: vec![Border::Undecided; num_edges],
            use_forest: has_opt("forest"),
            use_cut: has_opt("cut"),
        }
    }
}

struct UnionFind {
    parent: Vec<usize>,
}

impl UnionFind {
    pub fn new(n: usize) -> UnionFind {
        UnionFind {
            parent: (0..n).collect(),
        }
    }

    pub fn find(&mut self, x: usize) -> usize {
        if self.parent[x] != x {
            self.parent[x] = self.find(self.parent[x]);
        }
        self.parent[x]
    }

    pub fn unite(&mut self, x: usize, y: usize) -> bool {
        let x = self.find(x);
        let y = self.find(y);
        if x != y {
            self.parent[x] = y;
            true
        } else {
            false
        }
    }
}

impl SimpleCustomConstraint for CityCountConstraint {
    fn lazy_propagation(&self) -> bool {
        true
    }

    fn initialize_sat(&mut self, num_inputs: usize) {
        assert_eq!(num_inputs, self.edges.len());
    }

    fn notify(&mut self, index: usize, value: bool) {
        assert_eq!(self.borders[index], Border::Undecided);
        self.borders[index] = if value {
            Border::Wall
        } else {
            Border::Connected
        };
        self.decision_stack.push(index);
    }

    fn undo(&mut self) {
        assert!(!self.decision_stack.is_empty());
        let top = self.decision_stack.pop().unwrap();
        self.borders[top] = Border::Undecided;
    }

    fn find_inconsistency(&mut self) -> Option<Vec<(usize, bool)>> {
        stat(2);
        let t0 = std::time::Instant::now();
        let ret = self.find_inconsistency_impl();
        STAT[9].fetch_add(
            t0.elapsed().as_nanos() as u64,
            std::sync::atomic::Ordering::Relaxed,
        );
        if ret.is_some() {
            stat(3);
        }
        ret
    }
}

impl CityCountConstraint {
    fn find_inconsistency_impl(&mut self) -> Option<Vec<(usize, bool)>> {
        let mut union_find = UnionFind::new(self.num_vertices);

        let mut num_max_components = self.num_vertices;
        let use_forest = self.use_forest;
        let mut forest = vec![];
        for (i, &(u, v)) in self.edges.iter().enumerate() {
            if self.borders[i] == Border::Connected {
                if union_find.unite(u, v) {
                    forest.push((i, false));
                    num_max_components -= 1;
                    if num_max_components < self.city_count {
                        stat(4);
                        if use_forest {
                            return Some(forest);
                        }
                        let mut reason = vec![];
                        for j in 0..self.edges.len() {
                            if self.borders[j] == Border::Connected {
                                reason.push((j, false));
                            }
                        }
                        return Some(reason);
                    }
                }
            }
        }

        let mut num_min_components = 0;
        let mut comp = vec![!0usize; self.num_vertices];

        for i in 0..self.num_vertices {
            if comp[i] != !0 {
                continue;
            }
            let mut stack = vec![i];
            comp[i] = num_min_components;
            while let Some(u) = stack.pop() {
                for &(v, edge_idx) in &self.adj[u] {
                    if self.borders[edge_idx] != Border::Wall && comp[v] == !0 {
                        comp[v] = num_min_components;
                        stack.push(v);
                    }
                }
            }
            num_min_components += 1;
        }

        if num_min_components > self.city_count {
            stat(5);
            let cut_only = self.use_cut;
            let mut reason = vec![];
            for (i, &(u, v)) in self.edges.iter().enumerate() {
                if self.borders[i] == Border::Wall && !(cut_only && comp[u] == comp[v]) {
                    reason.push((i, true));
                }
            }
            Some(reason)
        } else {
            None
        }
    }
}

type Problem = (graph::InnerGridEdges<Vec<Vec<bool>>>, Vec<Option<i32>>);

fn combinator() -> impl Combinator<Problem> {
    Size::new(RoomsWithValues::new(Choice::new(vec![
        Box::new(Optionalize::new(HexInt)),
        Box::new(Spaces::new(None, 'g')),
        Box::new(Dict::new(Some(-1), ".")),
    ])))
}

pub fn serialize_problem(problem: &Problem) -> Option<String> {
    let height = problem.0.vertical.len();
    let width = problem.0.vertical[0].len() + 1;
    problem_to_url_with_context_pzprxs(
        combinator(),
        "sendai",
        problem.clone(),
        &Context::sized(height, width),
    )
}

pub fn deserialize_problem(url: &str) -> Option<Problem> {
    url_to_problem(combinator(), &["sendai"], url)
}

#[cfg(test)]
mod tests {
    use super::*;

    fn problem_for_tests() -> Problem {
        // https://puzsq.logicpuzzle.app/puzzle/166720
        let borders = graph::InnerGridEdges {
            horizontal: crate::util::tests::to_bool_2d([
                [1, 0, 0, 1, 1],
                [0, 1, 0, 0, 0],
                [0, 0, 0, 1, 1],
                [1, 0, 0, 0, 0],
            ]),
            vertical: crate::util::tests::to_bool_2d([
                [0, 1, 1, 0],
                [1, 1, 0, 0],
                [1, 1, 0, 0],
                [1, 1, 1, 0],
                [1, 1, 1, 0],
            ]),
        };
        let clues = vec![Some(1), Some(4), None, None, None, Some(2), None];
        (borders, clues)
    }

    #[test]
    fn test_sendai_problem() {
        let (borders, clues) = problem_for_tests();
        let ans = solve_sendai(&borders, &clues);
        assert!(ans.is_some());
        let ans = ans.unwrap();

        let expected = graph::BoolInnerGridEdgesIrrefutableFacts {
            horizontal: crate::util::tests::to_option_bool_2d([
                [1, 0, 1, 1, 1],
                [1, 1, 1, 0, 0],
                [1, 0, 0, 1, 1],
                [1, 0, 0, 0, 0],
            ]),
            vertical: crate::util::tests::to_option_bool_2d([
                [0, 1, 1, 1],
                [1, 1, 0, 1],
                [1, 1, 1, 1],
                [1, 1, 1, 1],
                [1, 1, 1, 1],
            ]),
        };
        assert_eq!(ans, expected);
    }

    #[test]
    fn test_sendai_models_agree() {
        let (borders, clues) = problem_for_tests();
        let expected = solve_sendai(&borders, &clues);
        assert!(expected.is_some());
        for model in [SendaiModel::Original, SendaiModel::Cell, SendaiModel::City] {
            for seed in [None, Some(1.0)] {
                let config = SendaiConfig { model, seed };
                let ans = solve_sendai_with_config(&borders, &clues, config);
                assert_eq!(ans, expected, "{:?}", config);
            }
        }
        for variant in 0..4 {
            let config = SendaiConfig::from_variant(variant);
            assert_eq!(solve_sendai_with_config(&borders, &clues, config), expected);
        }
    }

    /// Random small boards with prefectures enclosed in a large one: the answers with and without
    /// the "prep" step are the same.  Returns the number of boards with an answer on which the
    /// step was completed.
    fn prep_random(boards: usize, seed: u64) -> usize {
        let mut state = 0x9e3779b97f4a7c15u64 ^ (seed.wrapping_mul(0x2545f4914f6cdd1d));
        let mut rnd = move |n: usize| {
            state ^= state << 13;
            state ^= state >> 7;
            state ^= state << 17;
            (state % n as u64) as usize
        };
        let cell = "noverify,forest,cut,witness,twin,closed,tj,tjx,lite,tprune,share,area,incr";
        let (mut tried, mut applied, mut applied_some, mut some, mut unique, mut applied_unique) =
            (0, 0, 0, 0, 0, 0);
        let (mut big, mut big_some, mut big_unique) = (0, 0, 0);
        let mut cand_hist = std::collections::BTreeMap::new();
        while tried < boards {
            let h = 3 + rnd(4);
            let w = 3 + rnd(4);
            let mut region = vec![vec![0usize; w]; h];
            let m = rnd(3);
            for r in 1..=m {
                let size = 1 + rnd(5);
                let (mut y, mut x) = (rnd(h), rnd(w));
                for _ in 0..size {
                    if region[y][x] == 0 {
                        region[y][x] = r;
                    }
                    match rnd(4) {
                        0 if y + 1 < h => y += 1,
                        1 if y > 0 => y -= 1,
                        2 if x + 1 < w => x += 1,
                        3 if x > 0 => x -= 1,
                        _ => (),
                    }
                }
            }
            let borders = graph::InnerGridEdges {
                horizontal: (0..h - 1)
                    .map(|y| (0..w).map(|x| region[y][x] != region[y + 1][x]).collect())
                    .collect::<Vec<Vec<bool>>>(),
                vertical: (0..h)
                    .map(|y| {
                        (0..w - 1)
                            .map(|x| region[y][x] != region[y][x + 1])
                            .collect()
                    })
                    .collect::<Vec<Vec<bool>>>(),
            };
            let partition = graph::borders_to_room_partition(&borders);
            let clues: Vec<Option<i32>> = partition
                .rooms
                .iter()
                .map(|room| {
                    let (y, x) = room[0];
                    if region[y][x] == 0 {
                        Some(2 + [0, 0, 1, 1, 2, 2, 3][rnd(7)])
                    } else if rnd(10) == 0 {
                        None
                    } else {
                        Some(1 + rnd(room.len().min(3)) as i32)
                    }
                })
                .collect();
            tried += 1;
            let expected = solve_sendai_with_options(&borders, &clues, cell, None);
            let before = PREP_STAT.with(|c| c.get());
            let ans = solve_sendai_with_options(&borders, &clues, &format!("{cell},prep"), None);
            let after = PREP_STAT.with(|c| c.get());
            assert_eq!(ans, expected, "{:?} {:?}", region, clues);
            let is_unique = expected.as_ref().is_some_and(|a| {
                a.horizontal
                    .iter()
                    .chain(a.vertical.iter())
                    .flatten()
                    .all(|v| v.is_some())
            });
            some += expected.is_some() as usize;
            unique += is_unique as usize;
            if after.0 > before.0 {
                applied += 1;
                applied_some += expected.is_some() as usize;
                applied_unique += is_unique as usize;
                *cand_hist.entry((after.1 - before.1).min(20)).or_insert(0) += 1;
                if after.2 > before.2 {
                    big += 1;
                    big_some += expected.is_some() as usize;
                    big_unique += is_unique as usize;
                }
            }
        }
        eprintln!(
            "prep random: {tried} boards, {some} with answers ({unique} unique); prep finished on {applied} ({applied_some} with answers, {applied_unique} unique), with 3 or more cities {big} ({big_some}, {big_unique}); candidates {cand_hist:?}"
        );
        applied_some
    }

    #[test]
    fn test_sendai_prep_random() {
        assert!(prep_random(150, 0) > 0);
    }

    /// `SENDAI_PREP_BOARDS` boards (default 20000) from the seed `SENDAI_PREP_SEED` (default 1).
    #[test]
    #[ignore]
    fn test_sendai_prep_random_long() {
        let get = |name: &str, default: u64| {
            std::env::var(name)
                .ok()
                .and_then(|v| v.parse().ok())
                .unwrap_or(default)
        };
        prep_random(
            get("SENDAI_PREP_BOARDS", 20000) as usize,
            get("SENDAI_PREP_SEED", 1),
        );
    }

    #[test]
    fn test_sendai_serializer() {
        let problem = problem_for_tests();
        let url = "https://pzprxs.vercel.app/p?sendai/5/5/dj7ej83g14i2g";
        crate::util::tests::serializer_test(problem, url, serialize_problem, deserialize_problem);
    }

    #[test]
    fn test_sendai_large_clues() {
        {
            let borders = graph::InnerGridEdges {
                horizontal: crate::util::tests::to_bool_2d([[0, 0, 0]]),
                vertical: crate::util::tests::to_bool_2d([[0, 0], [0, 0]]),
            };
            let clues = vec![Some(6), None];
            let ans = solve_sendai(&borders, &clues);
            assert!(ans.is_some());
        }

        {
            let borders = graph::InnerGridEdges {
                horizontal: crate::util::tests::to_bool_2d([[0, 0, 0]]),
                vertical: crate::util::tests::to_bool_2d([[0, 0], [0, 0]]),
            };
            let clues = vec![Some(100), None];
            let ans = solve_sendai(&borders, &clues);
            assert!(ans.is_none());
        }
    }
}
