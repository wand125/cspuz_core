# Sendai-Miyagi in this fork

Upstream models Sendai-Miyagi with two lazy constraints: one checks the shapes of the cities,
one counts the cities of each prefecture. Both only report conflicts, so the SAT solver learns
the rules of the puzzle one conflict at a time, and boards with large prefectures do not finish.

This fork keeps those two constraints and adds redundant ones. The answers are the same; only
the speed changes. `cspuz_rs_puzzles::puzzles::sendai` offers three models:

| `SendaiModel` | What it adds |
|---|---|
| `Original` | Nothing: the model of upstream. |
| `Cell` (default) | Constraints on cells and borders. |
| `City` | `Cell`, plus explicit numbered cities in small prefectures. |

## The redundant constraints

- **Closed cities.** A city whose border is complete must have an identical city touching it.
  For each side of the city and each translation that makes the copy touch that side, one border
  that differs is enough to explain the conflict. Most shape conflicts are found this way, so the
  scan of unfinished cities is skipped (`lite`).
- **Incremental check (`incr`).** The shape constraint remembers which cells had a border decided
  or undone since its last successful check, and which closed cities rely on those cells for
  their partner. Only those cities are checked again. The conflicts and their order are the same
  as with the full check, so the search does not change; the check itself gets about ten times
  cheaper on large boards. `incrcheck` runs both and compares them.
- **Branch points.** In a prefecture with number k, the borders form a planar graph, and
  `T-junctions + 2 × crossings` is bounded by `2 × (k − 1 + components of the outline − 1)`.
  A border that ends on the outline counts once. When the outline is connected there is a lower
  bound too. A board that is one prefecture gets sharper bounds.
- **Translations (`twin`).** For a cell c and a translation t, a variable says "the city of c,
  moved by t, is a city too". Each cell needs one true translation, and a true translation copies
  the four borders of the cell. The variable of (c, t) and of (c + t, −t) is the same one.
- **Which translations are possible.** A city and its copy are disjoint, so the city meets each
  line of direction t at most once: `|t|₁ ≤ size ≤ number of lines`. The size is bounded by the
  prefecture: with number k at most `(n − (k − 2)) / 2` cells, unless the partner is in another
  prefecture. A translation is dropped when the region that can hold the city, and the region
  moved by t, do not touch.
- **Numbered cities (`City`).** In a prefecture with a number, when the model stays small, each
  city is a set of cells with its size, its translation and its partner as variables. This is
  what boards with a few large cities need; on most other boards it only costs time.

- **A pair of large cities, found before the search (`prep`).** Take a prefecture with number k
  whose area is more than k times the largest city the prefectures around it can hold. Its cities
  cannot all have their partner outside, so at least two of them are larger than any city around
  it, and at most k − 2 are small. A small prefecture enclosed in it needs partners in it for its
  cities without a partner of their own, and those are small. So the step lists every way to
  divide the enclosed prefectures (12 cells or fewer) and to place those partners. When each of
  them uses k − 2 cities, the rest is exactly two cities S and S + t, and for a given t there is
  at most one S: along each line of direction t the cells alternate between S and S + t, so a
  run of odd length rules t out. The borders common to all the candidates are fixed, and with 64
  candidates or fewer one of them is chosen by a variable. If some division leaves three or more
  cities, or there are too many to list, the step concludes nothing. Both models use it.

## Racing the models

No model is the fastest on every board. `cspuz_solver_backend` therefore has variants:

```rust
pub fn decode_and_solve_variant(url: &[u8], variant: usize) -> Result<Board, &'static str>
```

and the export `solve_problem_variant(url, len, variant)` for WebAssembly. Every variant gives
the same result. For Sendai-Miyagi, even variants are `Cell`, odd ones are `City`, and from 2 on
they use a random seed (`variant / 2`). Other puzzles ignore the variant. A caller starts one
thread or Web Worker per variant and takes the first result.

```sh
cargo build --release -p cspuz_solver_backend --bin sendai_check
target/release/sendai_check --variant 1 URL
target/release/sendai_check --race 2 URL
```

## Measurements

82 published boards with the standard rules, 60 seconds each, on a 24-core Linux machine
(a few boards at a time). The boards are not part of this repository.

| Model | Solved within 60 s | Under 1 s |
|---|---:|---:|
| `Original` | 73 | 62 |
| `Cell` | 80 | 80 |
| `City` | 79 | 69 |

All models agree on every board that two of them solve. The two boards left are an 11×11 board
that is a single prefecture of seven cities, and a 33×30 board with 55 prefectures.

Before `prep`, `Cell` solved 79 boards and only the race of the two models reached 80: a 12×12
board with a prefecture of 132 cells and four cities took `Cell` about a minute and `City` about
ten seconds. `prep` leaves one candidate there out of 614 and fixes every border, so the board
takes 0.02 s, and `Cell` alone solves the 80 boards in 2.4 s in total. It is the only one of the
82 boards where the step completes. On 200,000 random small boards the answers with and without
the step are the same (`test_sendai_prep_random_long`).

## Experiments

`SENDAI_OPT` replaces the switches of the model (see the comment of `SendaiModel`),
`SENDAI_SEED` sets the random seed, and `SENDAI_CITY_CAP` bounds the size of the numbered-city
model. `SENDAI_INFO=1` prints the number of translation variables, and `SENDAI_EXCLUDE="H V"`
forbids a known answer (in the format of `SENDAI_DUMP`), so that "no answer" proves it unique.
`sendai_check` also reads `SENDAI_DUMP` and `SENDAI_STAT_AT`.

More hooks exist for case analysis by hand: `SENDAI_FIX="H V"` fixes borders (`?` leaves one
free), `SENDAI_EXCLUDE` takes several patterns separated by `;`, `SENDAI_ONE=1` stops at the
first answer, and `SENDAI_TWINSET` restricts the translations of cells. The switches `tcount`,
`tline` and `tpref` (with `SENDAI_PICKROOM`, `SENDAI_TCOUNT_*`, `SENDAI_PICKANY`) let each city
pick one partner and bound the number of distinct translations in a prefecture by its number of
cities. They are slower on ordinary boards and no model uses them.
