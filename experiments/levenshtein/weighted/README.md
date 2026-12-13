# SIMD scheduling weights and an exact alphabet certificate

## Production change

For short patterns, use a shared alphabet **superset**: the inclusive interval
between the smallest and largest bytes in a candidate text group. Let `c` be
the number of positions in the pattern whose byte is in this interval. For
text length `n`, every alignment costs at least `n - c`: at most `c` text
positions can be free matches. Scan for the pattern as a subsequence with
one change: each out-of-range byte can consume any single text byte. On
success the skipped positions are insertions and the wildcards are paid
substitutions. This attains the lower bound. For example `a!b` against
`acdb` matches `a`, substitutes for `!`, skips `d`, and matches `b`.
The score is exactly `4 - 2 = 2`. Failure is not evidence of a distance.

[MyersAlphabet.lean](../../../FormLang/Experiments/MyersAlphabet.lean)
proves both inequalities and `exact` for arbitrary byte lists. It does not
prove the vector lowering. `certificate.hpp` performs the scan in the timed
shared C++ driver. Each lane holds a one-hot cursor. A matching bit doubles
it, advancing one position. Once the bit leaves the occupied pattern mask
(or wraps to zero), that lane is done. An entire suffix must succeed before
any answers are written. Failure goes back to normal Myers. The policy tries
16-bit lanes with at least four equal-length texts at least 24 times as long
as the longest pattern. These cutoffs affect profitability, not correctness.

Use `taskset -c 3 experiments/levenshtein/run.sh FILE --alphabet` from the
checkout root. The control disables only this probe. Each of four ABBA blocks
uses 51-call medians, checking every distance against scalar DP. Two CPU 3
72-word comparisons saved 1.8% each (0.39665 → 0.38949 ms, 0.34723 → 0.34105
ms). The first 88-word holdout was noisy and slightly slower (1.78649 →
1.80095 ms). Do not infer a universal win. The [gap report](../gap/REPORT.md)
counts skipped Myers iterations, **not** free work: scan time is included.

## Calibration and rejected changes

```sh
# From the root. See parent README for the two inputs.
scripts/check-proof.py FormLang/Experiments/MyersAlphabet.lean
python3 experiments/levenshtein/weighted/fit.py < experiments/levenshtein/weighted/calibration.txt
taskset -c 3 experiments/levenshtein/weighted/run.sh levenshtein-words.txt input.txt
```

The calibration harness uses Linux user-mode performance counters on one
pinned core. It builds the pre-adaptive driver and emitter at `def5ee3` in
scratch. It fits `cycles / (bytes × streams) ≈ α × blocks + β × (blocks−1)`
to individual full sweeps. The one-block median fixes α. A least-squares fit
on depths 2 and 12 fixes β. Depth 5 is held out. Nine shuffled passes, no
multiplexed counter extrapolation. The raw CPU 3 measurements are in
`calibration.txt`. For 750-byte streams on this Core Ultra X9 388H:

| Streams | Step α | Extra boundary β | Depth 5 error |
|---:|---:|---:|---:|
|1|6.664|2.121|+0.65%|
|2|4.203|1.341|−0.08%|
|3|3.595|1.450|−0.02%|
|4|3.252|1.782|+0.02%|

The full-grid gap uses the last row as *fixed weights*, not as a model of
elapsed time. This does not predict fused paths, branch overhead, changes in
CPU frequency or setup costs. Candidate 1 weights contiguous partitions with
rounded 325:178 costs. Candidate 2 reverses full suffix quads against medium
patterns. The reversal trades four-stream work for single-stream calls. It
cut vector steps but increased cycles, as the coefficients suggest. Neither
is enabled. Candidates 3/4 try the exact alphabet union or interval for
16-bit lanes. 5/6 also try 32-bit lanes. Only 4 is enabled on the live driver.

Workload validation includes binary strings, successful and rejected probes,
full lanes, all three Form surfaces and both pinned fixtures. These are local
implementation measurements, not language comparisons or CPU lower bounds.

In a reproduction of the seven-policy screen on CPU 1, the original driver
used 864,519 cycles and the weighted planner used 864,476 (effectively tied).
Reversing the medium groups used 933,927, while the interval certificate for
16-bit lanes used 848,235. `probe.py` is an experiment: it injects policies
into the pinned source only. The control and candidates share the added
dispatch code. The normal driver has no orientation experiment attached.

The integrated CPU 3 session `b9ee9b42aa7244058d82087dd656c1eb` recorded
0.2638 ms for Sys. Its separate `--alphabet` control
`8b6e887b82014bc18c301abca44a9f42` reduced the median of eight 51-call
medians from 0.46488 to 0.45574 ms (1.97%). All four ABBA blocks favored the
certificate. Absolute times varied with load. Use only the paired result to
attribute savings. The 72-word trace fell from 162,501 to 155,751 Myers
steps. The 88-word trace fell from 758,837 to 740,087 steps, with no claim
of lower wall time on that input. This shortcut removes one-block work,
so it does not change carry traffic.
