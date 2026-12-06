# CPU0 hot 512-word sum profile

This is a lookup-and-transfer latency predictor, not an x86 timing simulator. `profile.json` is keyed to the exact benchmark ELF (SHA-256), routine name, and byte offset from a 64-byte boundary. It covers only 512 hot `u64` words, offsets 0/8/16/24, repeated calls including harness overhead. Hardware: Intel Core Ultra X9 388H, family 6/model 204/stepping 2, microcode 0x11c, Linux 7.2.11-arch1-1, CPU0 pinned, powersave governor. Units are integer picoseconds representing rounded benchmark medians, not clock resolution or core cycles. The `perf` command was unavailable.

`profile.py fit` uses three prior race runs and six leaf implementations to freeze three predictors: a constant, per-leaf median, and per-leaf/per-alignment median. The two dispatch wrappers inherit their leaf prediction without a fitted dispatch cost. Earlier wrapper results were publicly visible during design but excluded from all fitting. Commit 59d0ed1 froze the models before three additional test processes. The 96 observations are 32 repeated cases per process, not 96 independent programs.

| Fresh set | Cases | Constant MAE | Leaf MAE | Leaf + alignment MAE | Worst alignment-model error |
|---|---:|---:|---:|---:|---:|
| All | 96 | 4.222 ns | 1.038 ns | 0.025 ns | 0.346 ns |
| Unfitted wrappers only | 24 | 4.016 ns | 0.948 ns | 0.043 ns | 0.094 ns |

The alignment model predicted the faster wrapper in 12/12 comparisons. The maximum observed error is **retrospective**, not a promised tolerance. No accuracy claim for new instruction schedules, cache-cold inputs, other cores, clock states, or other workloads. No release policy approved or changed.

From this directory: `python3 profile.py score results/test*.txt`. From repo root: `lake build FormLang.Experiments.TimingError && python3 pilot/x86/timing/certify.py`. The latter translates the recorded values into Lean: the kernel checks the alignment predictor has strictly lower total absolute error than both alternatives and all 96 observed errors are at most 346 ps. It does not prove the measurement apparatus faithful. To collect a new process after building the race harness, verify the ELF SHA against the profile, then run `taskset -c 0 ../race/target/release/form-sum-race` from this directory and score its saved output.

## Prospective decision experiment

Commit `b5a4641` froze two never-timed schedules (reverse each group of eight independent memory adds), transfer predictions from the old leaves, and a **hypothesized** ±500 ps radius. Predict only when intervals are strictly disjoint. Test: 3 fresh CPU0 processes × 4 offsets, 24 balanced rounds per case, 16,384 calls per batch, warmed 4 KiB inputs. The new direct C harness also changes code placement/call overhead. `python3 score_unseen.py results/unseen*.csv`: 9/9 predicted winners correct, three abstentions; all 24 medians within radius, worst error 253.5 ps. This is not a guarantee for arbitrary instruction permutations.

`cores.py` independently trained on leaves then tested dispatch wrappers on all 16 CPUs with reverse sweep order. 36/36 calls were correct, 28/64 comparisons abstained. Seven cores violated the absolute tolerance at least once (4,5,8,9,10,13,15); worst miss 1.537 ns. `recommend.py` abstains on those entire cores, untested workload conditions, or overlapping intervals. Example (from this directory):

```
python3 recommend.py --cpu 0 --words 512 --offset 8 --workload race-dispatch --cache hot --microcode 0x11c --artifact ff842f2955a4ce5baeed6ec3c4a951d1f951a319478ddef561860b7d8eb47dcd
python3 cores.py score
python3 -m unittest discover -s . -p 'test_decision.py'
```

The recommendation describes these stored measurements on this particular machine, not automatic attestation of the caller's machine or a release certificate. New workload, binary, firmware, or environment requires revalidation. `machine/` records actual PMU access across all cores. `measure_cycles.py` collected actual user-mode cycles of the new schedules on CPUs 0,4,12 (`results/cycles-*.csv`), not a conversion from ns. Includes loop and call overhead; each batch checks that the counter ran for its entire enabled duration. `memory/` characterizes dependent random loads vs footprint on CPU12; do not substitute those latencies for parallel streaming bandwidth.

**Identifiability limit:** If two runs have the same model inputs but different elapsed times, any single deterministic prediction for those inputs misses at least one by half their separation or more. More state or a distribution can improve the forecast but a finite test cannot establish an error bound on all future executions. Our intervals and empirical ranking are not admitted to the runtime release registry. Unmodeled areas include other instruction mixes, branch history, cold and concurrent workloads, GPU, devices, and thermal/power transitions. These are largely measurable gaps, not proofs that modeling them is impossible.
