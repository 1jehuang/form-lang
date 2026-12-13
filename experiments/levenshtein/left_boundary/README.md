# Sliding the left cut

The right-edge proof used a score already present in a register. On the left,
its mirror is distributed across horizontal carries. The previous experiment
read only up to a static limit. Here the proof itself **advances the next
scan**. Once we certify a range as unnecessary, we may inspect its carries to
certify an even longer range. We never scale up a partial sample.

## Invariant

Let `D` be the restricted prefix distance, `T=2r+1` the existing trial budget
and `F(p,j) = D(p,j)+j-p`. The initial value at `j=0` is zero. For any lane
we store `e ≤ F(p,start)` and every source before `start` is already safe to
omit. A horizontal step increases `F` by `1+H` in `{0,1,2}`. This is `2-A-B`
where the two raw sign bits are `A=not PH` and `B=MH`. The timed C++ driver
sums these increments in AVX2, then takes the minimum across all twelve lanes.

A path leaving at a left diagonal source `(p,j)` must still pay at least
`p-j` to return. For `j ≥ start` the full price is at least `e+2*(p-j)`.
Hence the next safe stop, capped at `p`, is

```
stop = p - floor(max(T-e,0)/2)
```

This is the largest cut licensed by **that inequality alone**. Equality to
`T` is not sufficient to skip a source. A new block inherits the previous
bound: diagonal edges were absent up to the previous left cut, so each new
row there costs exactly one deletion and `F` stays constant. Thus the first
scan can advance by a block width, except on first entry. Subsequent scans
advance only through certified columns. A final unscanned extension is safe:
its increments are nonnegative, so just forget them. The scans stop at `p`,
which the previous block always reached. A fresh state is used per rotation
and retry. Full controls, half-width fallback, small groups, mixed lengths
and non-triple cyclic groups retain their previous behavior.

[`MyersLeftEdge.lean`](../../../FormLang/Experiments/MyersLeftEdge.lean)
proves `raw_increment`, `scan`, `restart`, `advance`, `forgo`, `maximal` and
`trial`. The last theorem composes the two sides: either a restricted score
is exact, or the original threshold also requires a retry. It assumes a
valid certificate on the same masked grid. This is not a proof of the
native carry encoding, C++ indexing, wall time or global optimality.

## Measured stopping point

[Fourteen policies](screen.csv), one pinned CPU 3 thread, Core Ultra X9 388H.
The probe builds separate template variants against driver `3f86829` with
identical emitted kernels. Each number is the median of ten groups, five
forward/reverse passes. Wall measurements use 31 calls and exclude output
validation. Hardware cycles average 17 additional calls per group including
validation and destruction. Every timed result matches scalar DP.

* 0: previous right-only baseline. 1–2: one scan per stream, full or one-bit.
* 3–8: interleave three streams, one to three scans, alternating full and
  one-bit gain. The latter counts `1-B`, a lower bound on `2-A-B`.
* 9–13: four, five, six, eight or twelve full scans. Four cut the 72-word
  cycle count from 770,854 to 757,450 and the 88-word count from 3,563,460
  to 3,447,285. More scans improved at most 0.16% over four on the smaller
  fixture and none beat four on the holdout. The normal path uses four.

Integrated `--slide` controls, median of eight 51-call medians in ms, toggling
only the left optimization. Run order was legacy, words, words, legacy:

| Words | Right only | Both sides | Time saved |
|---:|---:|---:|---:|
|88|1.281595|1.239650|3.27%|
|72|0.250221|0.245334|1.95%|
|72|0.218940|0.214845|1.87%|
|88|1.020900|0.987261|3.30%|

The full-session 72-word control `92b207b0721c48ee8197ab8fcfad1e80` saved
1.71% by median, winning three of four ABBA blocks. The separate 88-word
control `92df63bf9da0419db38b182b22ce002f` saved 3.26%, winning all four.
The record video qualified by absolute median, not by a four-block win.
Absolute times across different sessions cannot isolate this optimization.
The [72](../gap/REPORT.md) and [88](../gap/HOLDOUT.md) traces include the
additional carry reads as a separate driver cost.

```sh
# From repo root. Set words and legacy to the fixture paths in the parent README.
scripts/check-proof.py FormLang/Experiments/MyersLeftEdge.lean
cd experiments/levenshtein
./left_boundary/check.sh
taskset -c 3 python3 left_boundary/probe.py "$words" "$legacy"
taskset -c 3 ./run.sh "$words" --slide
taskset -c 3 ./run.sh "$words" --gap
```

The sanitizer check uses Clang ASan and UBSan on the C++ driver, not the
assembly. It tests 3,696 extra pairs per surface and policy with randomized
patterns, duplicates, shifted words, boundary markers and poisoned scratch.
