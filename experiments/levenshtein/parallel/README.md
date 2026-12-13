# Multicore Form Myers (separate CPU experiment)

This measures warmed throughput of the **same tiled scheduler** at different
thread counts, not the single-core leaderboard or an upstream submission.
Follow the [parent instructions](../README.md) for the two pinned files.
Use Linux, GCC with OpenMP, GNU patch and the parent prerequisites:

```sh
lake build FormLang.Experiments.MyersFused
OMP_NUM_THREADS=6 taskset -c 6-11 experiments/levenshtein/parallel/run.sh \
  levenshtein-words.txt input.txt
```

Use a mask of distinct available cores and set the maximum thread count to
match. The runner patches a temporary copy of `../bench.cpp`, leaving the
normal build and history unchanged. It uses Form's emitted x86! AVX2 kernel
and the existing C++ hybrid driver, reference and clock. The timed difference
is in C++ scheduling, not a change to the Form ABI or instructions.

Whole pattern batches left workers idle behind a few expensive long-string
batches. For batches with at least four 64-bit blocks, split the text range
into tiles of up to four strings. Smaller batches stay intact. Dispatch jobs
in decreasing order of block count times text bytes, dynamically, one at a
time. Each job builds its own profiles and owns disjoint triangle entries:
pattern batches partition the lower index, then tiles partition the higher
index. Equal-length streams cannot cross tile boundaries. Carry memory is
private per thread and the entire block chain stays on that thread. The
extra job list and duplicate profiles are a tradeoff for load balance.

## Observed scaling

Intel Core Ultra X9 388H, CPUs 6-11, GCC 16.2.1, active waiting with threads
bound to cores. Median wall time per call in milliseconds, with speedup
relative to one thread in the same run. Three ascending and descending
sweeps yield six medians of 51 calls per cell. Take their median (average of
middle two), then divide unrounded times for speedups.

| Threads | 72 words (ms) | Speedup | 88 words (ms) | Speedup |
|---:|---:|---:|---:|---:|
| 1 | 1.20635 | 1.00x | 5.45202 | 1.00x |
| 2 | 0.62149 | 1.94x | 2.81519 | 1.94x |
| 3 | 0.45551 | 2.65x | 1.88693 | 2.89x |
| 4 | 0.33929 | 3.56x | 1.47960 | 3.68x |
| 5 | 0.29478 | 4.09x | 1.21478 | 4.49x |
| 6 | 0.25003 | 4.82x | 1.01745 | 5.36x |

Timing includes unary detection and counting, copies, planning, job sorting,
team dispatch, allocations, SIMD work, synchronization and output assembly.
Process startup, reading, length sorting, reference construction, initial
thread creation, warmup and validation are outside timing. Each change of
team size is checked before warmup. Every timed result matched the scalar
reference at all 2,556 and 3,828 pairs respectively (sums 554,324 and
1,454,164). This is a local observation, not a latency guarantee or proof.
