# Numberlink benchmarks

The solver partitions a row-scan canonical search into fixed-edge cubes, estimates
and balances their sizes, then solves the cubes with parallel SAT workers.
Idle workers can split a running cube. SAT rules, encoding, balancing and clause
sharing can be selected independently; see [the fork guide](../../NUMLIN-FORK.md)
for build commands and driver options.

## Three 25×25 magazine puzzles

Historical measurements use eight SAT workers, wedge SAT rules, strong cube
pruning, balance 4 and stealing. Verification uses `--balance-verify 10
--verify-floor 1e6`: large cubes are probed again and replaced if their children's
combined estimate exceeds ten times the parent estimate. The browser reference
is a single-solve measurement, while cube-and-conquer uses native workers.
The table predates the rowscan_dfs replacement below.

| Puzzle | Single solve, browser | Cube-and-conquer wall | Sum of cube times | Generated cubes |
|---|---:|---:|---:|---:|
| g34_nl5 | 1:09:37 | 394.4 s | 3,145 s | 476 |
| pp26_nl27 | 0:48:18 | 1,031.6 s | 8,235 s | 659 |
| g36nl05 | 36:26:57 | 20,798.6 s | 166,262 s | 2,107 |

The sum of cube times measures worker elapsed time, including interrupted work;
it is distinct from operating-system CPU time. Wall time includes generation
and scheduling. The magazine puzzle names and timings identify the measurements.

## Flow constraints

CPU: AMD Ryzen 9 9950X, x86_64 Linux, Rust 1.98.0, on a machine shared with other
jobs (one-minute load 15 to 20 of 24 threads). Each value is the mean of two
consecutive runs in seconds; the driver's elapsed time includes model
construction. `--flow off` reproduces the earlier model, `--flow auto` is the
default. Single is `numlin_sat --max 2` on one thread with rules off; cube is
`numlin_sat_cube --threads 8 --max 2` with its defaults. Every run reported one
answer.

| Board | Size | Single, flow off | Single, flow auto | Cube, flow off | Cube, flow auto |
|---|---|---:|---:|---:|---:|
| p2592 | 20×20 | 23.91 | 3.73 | 26.74 | 6.72 |
| p7933 | 20×20 | 41.18 | 11.89 | 32.74 | 8.70 |
| p10157 | 20×20 | 11.29 | 2.56 | 16.13 | 10.73 |
| pp26_nl27 | 25×25 | — | 16.14 | — | 34.05 |

The single model gains more than the cube driver. On pp26_nl27, one thread with
flow is faster than eight cube workers with flow, and both are far below the
earlier 1,031.6 s. The effect depends on the board: on g34_nl5, upstream's
single solve with these constraints (commit 6fcd631) took 2,309 s under similar
load, against 348 s for the cube driver without them.

## Cooperative flow search

Same machine, one-minute load 8 to 31 of 24 threads, so the seconds are
indicative; conflict counts do not depend on the load. Single is
`numlin_sat --rules off --flow on --max 2 --enumeration-stats` on one thread
(one run; a range where two runs at different load exist, with identical
conflict counts). Cooperative is `numlin_sat_coop --threads 8 --mode adaptive`
with its defaults: the same model in every worker, cubes split on flow
thresholds, learned clauses of at most 8 literals and LBD 4 exchanged every
512 conflicts. Seconds are the median of two runs, g34_nl5 a single run;
conflicts are summed over all workers. Every run reported one answer.

| Board (25×25) | Single s | Single conflicts | 8 workers s | Total conflicts | Leaves | Largest leaf |
|---|---:|---:|---:|---:|---:|---:|
| pp26_nl27 | 30.5 | 135,105 | 6.8 | 191,313 | 64 | 23,707 |
| p2593 | 95.9–96.8 | 387,383 | 24.4 | 552,935 | 64 | 142,770 |
| p113136 | 112.5–143.1 | 323,457 | 15.3 | 356,957 | 64 | 47,360 |
| p7934 | 421.9–455.9 | 1,048,278 | 58.6 | 1,278,312 | 64 | 207,233 |
| g36nl05 | 888.8–1,248.2 | 2,177,229 | 211.8 | 3,242,618 | 94 | 192,559 |
| p14492 | 1,065.4–1,595.0 | 2,923,244 | 159.5 | 3,171,819 | 94 | 259,011 |
| g34_nl5 | 3,718.5 | 4,902,207 | 837.8 | 10,909,516 | 99 | 892,440 |

Where the cubes are cut decides the cost. Total conflicts relative to the
single search with four workers on p2592, p10157, p5241, p7933 and pp26_nl27:
eight cubes cut on flow thresholds with the exchange 0.94 to 1.52 (geometric
mean 1.09), the same cubes without the exchange 1.39 to 1.87, and eight cubes
cut on edge variables with the exchange 1.61 to 2.32. Row-prefix cubes with
the same exchange, measured on four of these boards, needed 2.42 to 5.47
times.

The three split policies on the seven boards above, eight workers, geometric
mean over the boards: `--mode dynamic --cubes 16` 72.1 s, `--mode static
--cubes 64` 66.3 s, `--mode adaptive` 63.5 s. Static cubes keep the total work lowest
(g36nl05: 133 to 174 s) but leave one leaf with about a fifth of the search
(p14492: 226 to 227 s against 132 to 161 s for the dynamic split); the adaptive
policy stays static on the short boards and splits only on the long ones.

g34_nl5 is the exception: every flow-threshold policy doubles the work there,
and the row-prefix cube driver with flow (`numlin_sat_cube --threads 8`, as
run by numlin-solver's `--engine sat`) took 405 to 419 s.

## Cube-generator replacement

CPU: AMD Ryzen 9 9950X, x86_64 Linux, Rust 1.98.0. Two interleaved repetitions
per board compare the preceding cube generator with rowscan_dfs, using eight
workers and unchanged defaults: minimum 64 cubes, balance 4, 100 estimate probes,
strong cube rules, wedge SAT rules and stealing. Values are means in seconds.
OS CPU is process user + system time, including generation.

| Board | Size | Previous wall | rowscan_dfs wall | Change | Previous OS CPU | rowscan_dfs OS CPU |
|---|---|---:|---:|---:|---:|---:|
| g34_nl5 | 25×25 | 405.961 | 348.236 | -14.22% | 3,209.825 | 2,662.922 |
| p2592 | 20×20 | 29.727 | 22.208 | -25.29% | 219.376 | 155.395 |
| p7933 | 20×20 | 28.756 | 28.244 | -1.78% | 204.928 | 141.818 |
| p10157 | 20×20 | 23.014 | 14.167 | -38.44% | 172.492 | 104.673 |

All 16 runs exited successfully. [results.json](replacement/results.json)
contains each run's wall, user and system time and cube counts;
[build-equivalence.json](replacement/build-equivalence.json) records binary hashes
and identical frontiers across the measured and final builds. The
[method and replacement tables](CUBES-ROWSCAN_DFS.md) include both repetitions.

## Small public boards

The three URLs in [tasks.json](tasks.json) describe 15×15, 14×14 and 15×15
boards. The single-SAT series uses macOS 26.2 arm64 and Rust 1.99.0, one serial
run per configuration, an answer cap of two and a 600-second timeout. All 81
single/transform runs completed with one answer. Driver elapsed time includes
model construction and enumeration; the CSV also records process wall time.

| Task | Size | Single SAT, rules off | Single SAT, diag | Single SAT, diag+wedge |
|---|---|---:|---:|---:|
| 1 | 15×15 | 26.570 ms | 48.104 ms | 65.637 ms |
| 2 | 14×14 | 218.861 ms | 226.542 ms | 217.022 ms |
| 3 | 15×15 | 367.815 ms | 502.857 ms | 377.215 ms |

[Raw timings](timings.csv) include `numlin_sat_par -j 1 --transforms K` for
K = 0 through 7; [metadata](timings.meta.json) records the timestamp, compiler
and binary hashes. The added rules have different costs by board, so they
remain optional for the single and portfolio drivers.

To repeat a selected configuration after building release binaries, set `URL`
to an entry in tasks.json and run:

```sh
target/release/numlin_sat --max 2 --rules off "$URL"
target/release/numlin_sat_par -j 1 --max 2 --transforms 3 --rules diag,wedge "$URL"
target/release/numlin_sat_cube --threads 8 --cubes 64 --max 2 "$URL"
```
