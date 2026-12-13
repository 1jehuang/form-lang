# AVX2 vertical fusion experiment

This isolated experiment compares the incumbent `optimized<>` to processing
up to five neighboring 64-bit blocks of one text in register pairs. Each byte
loads one index, then visits blocks in ascending order. A block reads its own
previous-column state and the just-produced carry of the preceding block.
This is a topological reordering of `lev_first` / `lev_next` / `lev_next_last`.
The two carry vectors use the same complemented-positive and negative encoding
as those kernels. Only group boundaries need a memory carry. With 2 to 5
blocks in one group, even the carry pointer can be null. Each final block
state is returned separately for the driver's usual masked popcount.

## Observations

Intel Core Ultra X9 388H, Linux CPU 2, GCC 16.2.1 `-O3 -mavx2 -mpopcnt`.
Three runs, each with 10 warmup rounds and 201 measured rounds, shuffling all
policies per round. `results.txt` reports p10/median/p90 in microseconds for
one entire sorted-input call, including profile construction, not parsing,
sorting, checking or output destruction. Clock speed varied. Table entries
are medians of the three within-run percentage changes in median elapsed time
relative to policy 0. Negative means faster.

| Policy ID | Sweep selection | words | legacy |
|---|---|---:|---:|
| 0 | unmodified driver | 0% | 0% |
| 1 | instrumented driver, fusion disabled | -0.22% | -0.02% |
| 2 | all multiblock sweeps, depth 2 | +14.76% | +19.15% |
| 3 | all, depth 3 | +6.64% | +9.54% |
| 4 | all, depth 4 | +5.14% | +6.50% |
| 5 | all, depth 5 | +3.92% | +6.63% |
| -2 | single stream only, depth 2 | -2.95% | -0.50% |
| -3 | single stream only, depth 3 | -3.66% | -0.71% |
| -4 | single stream only, depth 4 | -3.43% | -0.71% |
| -5 | single stream only, depth 5 | -4.07% | -0.93% |
| 6 | single stream, 2 to 5 blocks only, no cyclic changes | -3.93% | -0.85% |

Prefer policy 6 for simplicity. It requires only four whole-pattern kernels.
Replacing independent concurrent streams with serial vertical sweeps was
consistently worse. These local measurements are not cycle guarantees.

## Reproduce

Use the two files from the parent README as `$JCODE_SCRATCH_DIR/levopt/words`
and `legacy` respectively. Provide `native.s`, `sys_simd.s`, `asm_simd.s`,
`sys_row.o`, `asm_row.o` from the parent `Emit.lean` at `a46a1e3` in
`$JCODE_SCRATCH_DIR/levopt/profile`. Run `./run.sh` here on AVX2 Linux with
CPU 2 available. It extracts the driver sources at that revision with `git show`
and builds in `levopt/fusion`. To repeat, run `taskset -c 2 ./measure ../words
../legacy` from that scratch directory.

Every measured call and warmup matched scalar DP for all 2,556 and 3,828
pairs. The harness also runs the parent edge tests at each depth, checks the
bounded driver on prefixes with empty, duplicate and random byte strings at
block boundaries, and compares all 20 sweep variants' final states and any
outgoing carry against emitted AVX2 sweeps at lengths 0 through 750 (sampled).
These are differential tests, not a proof.
