# Phase 2 library-driver comparison

`generate.py` creates three original 20×20 boards. A serpentine Hamiltonian path
is mixed with 5,000 seeded endpoint backbite moves and split into contiguous
segments of 12–30 cells; each segment's endpoints become a pair of clues.
`boards.json` records the seeds, dense clues, and encoded boards. No published
puzzles are used here.

The unchanged checkpoint-capable release driver was copied to
`numlin_sat_cube-before` before moving its source. The library-based release
driver is saved as `numlin_sat_cube-after`. Both are local, ignored artifacts.
Build with `nice -n 15 cargo build --release -j 4 --bin numlin_sat_cube` from the
workspace root. `benchmark.py` runs `--threads 4` with all other settings at their
defaults, sequentially alternating before/after. Two batches reverse the starting order:
15 measured runs per binary per board in before/after order, then 15 in
after/before order. Each batch has one excluded warmup per binary per board.
All 30 measured trials per binary per board are pooled for the final medians. It records both process wall time and
reported driver elapsed time, complete stdout/stderr, exit codes, binary hashes,
and the 1-minute system load before/after every run. It waits in 15-second steps
when the 1-minute load exceeds 7 on this 14-logical-CPU Mac.

```sh
python3 benchmarks/numlin/phase2/benchmark.py --rounds 15 --max-load 7 --output timings-forward.json
python3 benchmarks/numlin/phase2/benchmark.py --rounds 15 --max-load 7 --after-first --output timings-reverse.json
python3 benchmarks/numlin/phase2/summarize.py
```

`timings.json` contains all raw measurements and pooled medians;
`timings-forward.json` / `timings-reverse.json` preserve the complete individual
batches, including their separate medians. The forward batch showed gains
slightly outside the requested ±1% band on two boards; reversing order was
predeclared before the second batch to check ordering bias, without discarding
any measured trial. `cli-equivalence.json`
compares exit status and stdout/stderr byte content after normalizing time
values only, using generated 20×20 lanes, handmade crossed pairs, and a rejected
argument combination, with 1 and 4 threads. The original source snapshots are
also saved locally beside the two binaries and ignored by git.

`initial-timings.json` and `initial-benchmark.log` preserve an interrupted
preliminary run. It was stopped during a high-load wait to fix argument-order
handling of the library's quiet flag; final results use the rebuilt driver in
`timings.json`. Preliminary measurements are not pooled into the final medians.
