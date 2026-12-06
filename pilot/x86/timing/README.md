# CPU0 hot 512-word sum profile

This is a lookup-and-transfer latency predictor, not an x86 timing simulator. `profile.json` is keyed to the exact benchmark ELF (SHA-256), routine name, and byte offset from a 64-byte boundary. It covers only 512 hot `u64` words, offsets 0/8/16/24, repeated calls including harness overhead. Hardware: Intel Core Ultra X9 388H, family 6/model 204/stepping 2, microcode 0x11c, Linux 7.2.11-arch1-1, CPU0 pinned, powersave governor. Units are integer picoseconds representing rounded benchmark medians, not clock resolution or core cycles. The `perf` command was unavailable.

`profile.py fit` uses three prior race runs and six leaf implementations to freeze three predictors: a constant, per-leaf median, and per-leaf/per-alignment median. The two dispatch wrappers inherit their leaf prediction without a fitted dispatch cost. Earlier wrapper results were publicly visible during design but excluded from all fitting. Commit 59d0ed1 froze the models before three additional test processes. The 96 observations are 32 repeated cases per process, not 96 independent programs.

| Fresh set | Cases | Constant MAE | Leaf MAE | Leaf + alignment MAE | Worst alignment-model error |
|---|---:|---:|---:|---:|---:|
| All | 96 | 4.222 ns | 1.038 ns | 0.025 ns | 0.346 ns |
| Unfitted wrappers only | 24 | 4.016 ns | 0.948 ns | 0.043 ns | 0.094 ns |

The alignment model predicted the faster wrapper in 12/12 comparisons. The maximum observed error is **retrospective**, not a promised tolerance. No accuracy claim for new instruction schedules, cache-cold inputs, other cores, clock states, or other workloads. No release policy approved or changed.

From this directory: `python3 profile.py score results/test*.txt`. From repo root: `lake build FormLang.Experiments.TimingError && python3 pilot/x86/timing/certify.py`. The latter translates the recorded values into Lean: the kernel checks the alignment predictor has strictly lower total absolute error than both alternatives and all 96 observed errors are at most 346 ps. It does not prove the measurement apparatus faithful. To collect a new process after building the race harness, verify the ELF SHA against the profile, then run `taskset -c 0 ../race/target/release/form-sum-race` from this directory and score its saved output.
