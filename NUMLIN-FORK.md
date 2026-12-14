# Numberlink fork

This fork of [semiexp/cspuz_core](https://github.com/semiexp/cspuz_core) adds
Numberlink SAT options and pruning rules, upstream's flow constraints as an
option, fixed-edge and assumption APIs,
Glucose interruption, conflict budgets and learned-clause sharing, four native
drivers, and a C ABI for browser workers.

## Build

Install Rust and a C++17 compiler, and initialize the repository's submodules.
Cube generation is supplied by the MIT-licensed
[rowscan_dfs](https://github.com/wand125/rowscan_dfs) crate, pinned to commit
`34d6d4f22022179586947be8d2b2a94101dc9a88`; Cargo fetches it automatically.

```sh
git submodule update --init --recursive
cargo build --release -p cspuz_solver_backend --bins
cargo test --release -p cspuz_rs_puzzles numlin
cargo test --release -p cspuz_solver_backend
```

The Glucose extensions are stored in `cspuz_core/lib/glucose_extensions/core`.
The build compiles these source/header replacements ahead of the pinned Glucose
submodule's include directory; no submodule edits are required.

## Native drivers

Each driver takes a Numberlink puzzle URL as its final argument. `--max 2`
checks uniqueness; `--max N` caps enumeration at N answers.

```sh
target/release/numlin_sat --max 2 URL
target/release/numlin_sat_par --threads 8 --transforms 0,1,2,3,4,5,6,7 --max 2 URL
target/release/numlin_sat_cube --threads 8 --cubes 64 --max 2 URL
```

`numlin_sat` builds and solves one SAT model. `numlin_sat_par` races models
under rotations, reflections and random seeds; the first finished result wins.
`--transforms K,K,...` restricts its transform portfolio.
`numlin_sat --enumeration-stats` reports conflicts on the ordinary enumeration
path. The older `--stats` runs the assumption solver with a private selector.

### Cooperative flow search

`numlin_sat_coop` is a wrapper around the native library entry point
`cspuz_solver_backend::numlin_coop::run(args)`. Pass the same string arguments
as on the command line, excluding the executable. Use `--quiet` to suppress
stdout in a worker process. The function returns the same `DriverResult` type
as the row-scan driver. The first grid uses the input orientation. For a
partition, `cubes` counts all leaves and `cubes_solved` counts exhausted
leaves. Unsplit searches count as a single root. The process can be stopped
to cancel a solve. A completed run returns code 0 regardless of answer count.

The cooperative driver defaults to four workers,
`--flow on --rules off --max 2`, and uses one persistent solver per worker.
All workers keep the original board coordinates.

```sh
target/release/numlin_sat_coop --threads 4 --mode portfolio URL
target/release/numlin_sat_coop --threads 4 --flows on,diagonal,left,right --share edges URL
target/release/numlin_sat_coop --threads 4 --mode static --split height --cubes 8 URL
target/release/numlin_sat_coop --threads 4 --mode dynamic --split height URL
target/release/numlin_sat_coop --threads 8 --mode adaptive URL
```

- `--mode portfolio` runs full searches. `--flows` cycles through the supplied
  orientations. Each repeated orientation gets a different seed for initial
  variable activities. The first copy retains standard activity unless
  `--seed N` starts the sequence at a positive index. `--mode race` runs the
  same searches independently, with private answers and no exchange.
- `--mode static` partitions by complementary SAT assumptions, breadth first,
  up to `--cubes N` leaves (twice the number of partition workers by default).
  `--mode dynamic` starts with one empty prefix. After a slice, a busy worker
  can keep one child and donate the opposite child if another worker is idle.
  Supply `--cubes N` in dynamic mode to prepare a static frontier first.
  `--split-after N` requires at least N conflicts since claiming or dividing
  the current path before donating again. The default allows donations
  after the first slice with conflicts. Clause exchange has its own interval.
  All partition modes require a single flow orientation. The partition covers
  the full SAT model, without row-scan canonicalization.
- `--mode adaptive` prepares up to eight leaves per partition worker (one
  unsplit root with a single worker). Override the target with `--cubes N`.
  Each worker starts donating only after 262,144 conflicts across all its
  paths (`--split-warmup N`). When capacity is available, the worker can
  divide a path that has accumulated at least four times the median conflicts
  of finished leaves or is the last outstanding path. Both cases require at
  least 16,384 conflicts since the last claim or split. A positive
  `--split-after N` sets this minimum.
- `--split height` ranks order literals on the two middle cuts, trying central
  thresholds first and falling back to edges. `--split edge` considers edges
  directly. Lookahead tries up to `--probes N` open variables (default 128)
  and maximizes the product of the two propagation counts. Failed probes are
  skipped as candidates and never used to delete branches.
- `--whole-worker` reserves one of the split workers for an overlapping full
  search. Either a complete partition or exhaustion of the full search
  suffices. `--share-closed` also exports the negation of each exhausted
  nonempty prefix, regardless of the size and LBD limits for learned clauses.
- `--share all` exchanges learned clauses inside each matching encoding after
  a fingerprint check. Across orientations only clauses entirely on edges
  are sent, translated by edge index and polarity. `--share edges` forces this
  filter within each group too. `--share none` shares only answers. The
  defaults are `--share-max-size 8 --share-max-lbd 4 --interval 512`.
  Zero LBD disables the LBD cap. The interval is a conflict budget checked
  at restarts, so a slice can exceed it. Only the most recent 100,000 distinct
  clause entries are kept for exchange.
- A solver publishes answers as full edge grids. The common list is deduplicated
  even if multiple auxiliary assignments project to the same grid. Each worker
  installs all missing answer blockers before importing any accompanying
  clauses. Blockers never expire. `--check-shared` checks exports and
  translated imports on independent models with the applicable blockers
  and tracks live partition leaves. Use it on small instances.
  `--check-answers` replays every answer with all edges fixed in a fresh
  unsplit model with flow off. It checks pairwise differences and reports
  the number of differing edges without printing any grids.

Reported conflicts include losing workers up to shutdown. The cube count,
median and maximum refer to completed leaves. Work before a donation stays
with the donating branch. With a cap or an overlapping winner, some leaves
can remain unfinished.

### Row-scan search

`numlin_sat_cube` partitions the row-scan search into fixed-edge cubes, balances
them using Knuth estimates, then schedules SAT workers with idle-worker stealing.
Its defaults are SAT `--rules wedge`, `--cube-rules strong`, `--balance 4` and
100 probes per estimate. `--cubes M` sets a minimum initial frontier size;
balancing and stealing can create additional cubes. `--balance 0` disables
estimate balancing; `--no-steal` disables stealing. `--transform K` selects one
of eight board symmetries. See [the cube method](benchmarks/numlin/CUBES-ROWSCAN_DFS.md).

For a whole-board search in the cube driver, use `--root --threads 1 --no-steal`.
The initial queue contains one empty cube, bypassing the row-scan splitter
and its canonicalization. `--root` cannot be combined with `--cubes-file`.

All drivers accept `--rules off` or a comma-separated subset of `diag,wedge,g2`,
`--full-cover`, `--short-only`, `--log-encoding` and `--edges-only`. Single and
portfolio drivers default to rules off. Full coverage requires every non-clue
cell to have degree two and disables the diagonal/wedge shortening rules.
Short-only asks whether any solution leaves a non-clue cell unused. Diagonal
and wedge rules select canonical paths and can change raw route counts; G2
adds a planarity check. Edges-only omits clue-ID integer variables and skips
the diagonal rule.

`--flow auto|on|off|diagonal|left|right` controls the redundant flow constraints based on upstream
cspuz_core ([pull request 338](https://github.com/semiexp/cspuz_core/pull/338)).
Each pair is oriented and treated as one unit of flow; an integer at every grid
corner holds the net flow across the cut ending there, and neighbouring corners
differ by at most one where a line crosses and by a fixed amount elsewhere. The
constraints do not change any answer set. `auto`, the default in every driver
and in `NumlinOptions`, enables them on boards of at least 225 cells, as
upstream does. They are skipped with `--log-encoding` and when a label does not
occur exactly twice. The web backend reads the same choice from the `flow`
request field.

The explicit orientations use the same cuts as `on`. Orient each path from
the lower to the higher endpoint score, breaking ties in row-major order.
The two scores are `y` and `x` for `on`, `y+x` and `y-x` for `diagonal`,
`2y-x` and `y+2x` for `left`, and `2y+x` and `-y+2x` for `right`.
Flipping a path changes any net flow by a multiple of two, so the two
projections can still share the parity variables. These variants change
search order and pruning. The `diagonal` orientation is independent of the
`diag` shortening rule. See [the measurements](benchmarks/numlin/README.md#flow-constraints).

Cube enumeration counts the row-scan canonical partitions, including answers
completed while splitting. `--exact-count` also performs unrestricted SAT
enumeration when the cube count is below the answer cap, replacing that count.
Full-cover uses an unrestricted SAT root. Native short-only tests the
canonical partitions; use `--exact-count` to request unrestricted verification.

```sh
target/release/numlin_sat_cube --threads 8 --dump-cubes cubes.json URL
target/release/numlin_sat_cube --threads 8 --cubes-file cubes.json --cube-stats stats.jsonl URL
target/release/numlin_sat_cube --threads 8 --assumptions --budget 10000 --resplit 4 URL
target/release/numlin_sat_cube --threads 8 --share-pool --share-max-size 8 URL
```

External cubes include board dimensions, transform, fixed edges, scan position,
weights and completed-answer count. Assumption mode reuses each worker's model;
conflict budgets permit re-splitting. `--fixed-units` uses a common SAT encoding
with dependency-tagged cube units. `--share-pool` enables this mode and exchanges
only cube-independent learned clauses; it is opt-in. `--check-shared` verifies
exported clauses against a separate base model, and `--verify-cubes` compares
cube answers with fresh models.

### Checkpoint / resume

```sh
target/release/numlin_sat_cube --threads 4 --checkpoint run.jsonl URL
# Run the same command again after a stop or reboot.
```

`--checkpoint FILE` creates a JSON Lines log, or validates and resumes an
existing one. Keep the same URL, `--threads`, transform, answer cap and all
other options: dimensions after transformation, transform, max, initial cube
count and hash must match. A mismatch or corrupt interior record exits with
code 2. Finished initial cubes are restored before scheduling; descendants of
an unfinished initial cube are searched again. Long-running unfinished cubes
are split before workers start, as described below. An already reached answer cap
or a fully completed frontier returns without starting SAT workers.

Every appended line is flushed and `sync_data` is called. The first line is
`{"type":"header","version":1,"width":W,"height":H,"transform":K,"max":M,"cubes":N,"cubes_hash":"0123456789abcdef"}`.
Subsequent record types are `start` (`cube`, session seconds `t`, `session`),
`done` (`cube`, capped subtree `answers`, session
seconds `t`, `session`), `answer` (the first model's full edge-grid `edges`
array of `[y,x,bool]`), `first` (`elapsed_total`), and `time` (`session`,
`elapsed`). `start` is written once per session when an initial (depth-0) cube
is first handed to a worker, or when its resume split begins. Children do not
receive `start` or `done`. Only resolved depth-0 cubes receive `done`;
interrupted work does not. The first answer and first-solution time are written once. A solution
counted by a split phase records `first` only: its model is not re-enumerated,
so `answer` appears once a SAT cube returns a model. Time is saved
every 60 seconds during scheduling and at normal exit. The session number is
one above the largest recorded session; prior elapsed time is the sum of the
maximum `time.elapsed` / `done.t` / `start.t` in each previous session. `elapsed:` still
reports this invocation, with `total elapsed (with checkpoint):` added.
`first solution: elapsed ...` is printed once when a first solution is obtained;
with checkpoints it includes the accumulated total, and a restored first
solution is not announced again.

For each unfinished initial cube, previous work is
`prev(i) = sum(session_end - start.t)` over sessions containing a `start` for
that cube, where `session_end` is the maximum of all `time.elapsed`, `done.t`
and `start.t` in that session. Completed cubes are excluded. On resume,
`--resume-split-secs S` splits cubes with `prev(i) >= S` before scheduling,
in descending order of previous work. The default is the value of
`--heavy-steal-secs` (600 seconds by default); `--resume-split-secs 0`
disables this behavior. This option has no effect without `--checkpoint`.
Resume splits use the heavy-steal partition size (`--heavy-steal-parts`,
default `4 * threads`, at least `--resplit`), even without `--balance-verify`
or with `--no-steal`. Their children go ahead of other queued cubes, with
the longest-running parent's group first and heavier children first within
each group. Solutions completed while splitting count toward the parent;
an exhausted split writes `done` immediately, otherwise all children must
resolve before the parent receives `done`. If interrupted again, that root's
new session time is included on the next resume. Older logs without `start`
remain readable but have no per-cube previous time to use for resume splits.

Each split prints `[resume-split] cube i (previous sessions X s, est E) -> N parts`
to stdout. The resume summary ends with `, resplit K cubes`, including when
`K` is zero.

A malformed final JSON line is warned about and its incomplete bytes are
removed before appending, so subsequent resumes can parse the log. Valid
records are retained and only appended to. Do not share one checkpoint file
between concurrent processes.

`cubes_hash` is FNV-1a 64-bit over the initial cubes in `--dump-cubes` order,
ignoring weights: concatenate `y,x,int(v);` for each fixed edge, then
`|next\n` for each cube. The offset basis is `0xcbf29ce484222325`, the prime
is `0x100000001b3`, and every multiply is reduced modulo 2^64. Python:

```python
import json
cubes = json.load(open("cubes.json"))["cubes"]; h = 0xcbf29ce484222325
for c in cubes:
    for b in ("".join(f"{y},{x},{int(v)};" for y,x,v in c["edges"]) + f"|{c['next']}\n").encode():
        h = ((h ^ b) * 0x100000001b3) & ((1 << 64) - 1)
print(f"{h:016x}")
```

### DFS prefilter and partition verification (2026-11-07)

```sh
target/release/numlin_sat_cube --threads 8 --dfs-ratio 300 URL
target/release/numlin_sat_cube --threads 8 --dfs-budget 1000000 --dfs-recurse 2 URL
target/release/numlin_sat_cube --threads 8 --balance-verify 10 --verify-floor 1e6 URL
```

`--dfs-budget STEPS` runs the row-scan DFS (`rowscan_dfs::solve_cube_budget`) on
each cube before its SAT solve; a cube the DFS exhausts with no solution is
closed without SAT, while a cube with solutions still goes to SAT so that the
canonical count comes from one engine. `--dfs-ratio R` sets the budget to
`R x estimate` (`--dfs-min` floors it, `--dfs-budget` caps it). `--dfs-recurse D`
splits a budget-exhausted cube and retries its children up to depth D
(`--dfs-grow F` scales the budget per depth). Measured on 20x20 boards, `--dfs-ratio 300`
cuts wall time by 54-76%; on 25x25 boards where SAT wins it is a loss (+17..+79%),
so the default is off and the choice belongs to the board, not the cube.

`--balance-verify F` now re-estimates a suspicious cube by splitting it into
`--verify-children N` (default 32) parts and summing their estimates, and by the
DFS progress estimate after `--verify-progress-steps B` (default 100000) steps;
either exceeding `F x` the parent replaces it by its children. A depth-0 victim
that has run longer than `--heavy-steal-secs S` (600) or whose children estimate
above it is stolen into `4 x threads` parts (`--heavy-steal-parts`). Stolen
parts queue behind earlier split groups, heaviest first within a group.

## Web backend

`numlin_web.rs` and `numlin_json.rs` expose `numlin_cubes`, `numlin_solve_cube`,
`numlin_split_cube` and `numlin_estimate_cube`, alongside `solve_problem` and
`enumerate_answers_problem`. Inputs use UTF-8 URLs and JSON; replies are JSON
prefixed by a four-byte little-endian byte length. Copy a reply before calling
again, because calls reuse the reply buffer. Browser workers provide concurrency;
cube estimation inside a wasm instance is sequential. Full-cover and short-only
web requests use an unrestricted SAT root.

`numlin_coop/web.rs` adds `numlin_coop`, a message driver for the cooperative
flow search with the same calling convention. A wasm instance has no threads,
so each Web Worker holds one `NumlinSearch` and advances it one conflict budget
per `step` message. Worker zero also owns the clause pool and the partition:
`start` checks that every instance reports the same encoding fingerprint, and
each `sync` commits one step report and returns the next assignments. The page
only relays messages. The pool, the exchange limits, the split candidates and
the adaptive donation rule are the ones the native driver uses, and the tests
compare the answer sets of both drivers with a single flow search. No shared
memory is involved.

With the Rust `wasm32-unknown-emscripten` target and Emscripten installed, build
the ES module and wasm bundle from this checkout:

```sh
export CARGO_TARGET_WASM32_UNKNOWN_EMSCRIPTEN_LINKER="$PWD/util/emcc_wrapper"
export CARGO_TARGET_WASM32_UNKNOWN_EMSCRIPTEN_RUSTFLAGS="-Cpanic=abort -Clink-arg=-sMODULARIZE=1 -Clink-arg=-sEXPORT_ES6=1 -Clink-arg=-sALLOW_MEMORY_GROWTH=1 -Clink-arg=-sINITIAL_MEMORY=268435456 -Clink-arg=-sSTACK_SIZE=16777216 -Clink-arg=-sFILESYSTEM=0 -Clink-arg=-sENVIRONMENT=web,worker,node -Clink-arg=-sEXPORTED_RUNTIME_METHODS=HEAPU8 -Clink-arg=-sDEFAULT_TO_CXX=1"
cargo build --release --lib -p cspuz_solver_backend --target wasm32-unknown-emscripten --no-default-features
```

The output is `target/wasm32-unknown-emscripten/release/deps/cspuz_solver_backend.js`
and the corresponding `.wasm`. The linker wrapper retains Rust callback exports
and adds the public C ABI exports.

## Benchmarks and license

See [the benchmark summary](benchmarks/numlin/README.md) for single-solve,
cube-and-conquer and cube-generator replacement measurements.

The upstream [MIT license](LICENSE) and semiexp copyright are retained, together
with the existing Glucose and MiniSat notices. Glucose replacement files retain
their original license headers. The rowscan_dfs dependency is MIT licensed.


The cube driver is also available as `cspuz_solver_backend::numlin_cube::run(args)`
with the same arguments as `numlin_sat_cube` (excluding the executable name).
Its public `DriverResult` contains `code` (the CLI exit code), `solutions` (capped
by `--max`), `first` (the first solution's horizontal/vertical edge grids in the
selected transform), `elapsed_seconds`, `cubes`, `cubes_solved`, and `dfs_splits`.
The CLI is a thin wrapper and retains its output and exit status. Library callers
may pass `--quiet` to suppress stdout while retaining stderr progress; no global
output redirection is used. A first model already obtained by SAT is retained
once; if only a splitting phase found solutions, a missing model is materialized
once after the workers finish, outside search loops and scheduler locks.
