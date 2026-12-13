# Escaping the full-sweep floor

**This is the fixed-radius control.** See the [checked adaptive trial](../adaptive/README.md) for the current default.

**Question.** The window packing already filled all four lanes for every
one of the 36 pairs among the nine long words. Must each lane see every
text byte at every pattern block? No. This is an application of diagonal
banding to the existing multi-stream Myers sweeps, not a claim to have
invented banding or improved worst-case asymptotic complexity.

For equal lengths `n`, substitutions alone cost at most `n`. Any path that
reaches offset `d` from the diagonal must pay for at least `d` insertions or
deletions to get there and `d` more to return. So no optimum leaves radius
`r = floor(n/2)`. Keep all axial edges, but allow diagonal edges only inside
rectangles covering the corridor. In the block starting after `p` rows, run
only the text interval `[max(0,p-r), min(n,p+64+r))` (zero-based bytes).
There is no guess, threshold failure, fallback recomputation or input lookup.

The first column at the left cut has vertical deltas +1, the normal sweep
initialization. On the right, previously omitted columns extend the last row
by +1 insertions. The current complemented carry encoding represents this as
two zeros. Initialize only the newly exposed slots. The two ends of the block
have identical +1 tails past its right edge, so their difference there is the
same as at the final column. The existing score reduction still telescopes.
Historical search controls with different encodings keep full sweeps.

[MyersCorridor.lean](../../../FormLang/Experiments/MyersCorridor.lean) proves
`preserve` by induction over the three optimal first edits. `driver_grid`
proves equality of the forward 64-row masked recurrence and ordinary distance
for all equal-length byte strings. `vertical`, `horizontal` and `recover` prove
the boundary rules and cancellation. The C++ dispatch, assembly and runtime
are checked experimentally, not verified end to end. The arithmetic does not
imply unrestricted optimality. A different algorithm can skip still more.

## Same-driver holdouts

On Core Ultra X9 388H, CPU 3. Median of eight group medians per side, 51
calls per group in four full/corridor/corridor/full blocks. The control
uses identical profiles, kernels and allocation. Pairwise scalar DP checks
run after each call. Both paths include setup, result assembly and scratch.

| Words | Full steps | Clipped steps | Full ms | Clipped ms | Time saved |
|---|---:|---:|---:|---:|---:|
| 72 | 184,613 | 167,252 | 0.28330 | 0.26157 | 7.7% |
| 88 | 934,613 | 789,938 | 1.67769 | 1.44908 | 13.6% |

Matched sessions: `bd610c60bbde4ccfb2d2c2497c8a9a64` and
`ca593722b3824faa9dde31dc7eeef223`. The [main leaderboard](../matrix/ALL-RUNS.md)
is a separate timing run. Its fastest Form time of 0.2791 ms did not beat
the prior absolute 0.2649 ms record. Use paired results to assess this change.
An earlier run `37c6155d47ec472b89487c9a3263fbde` was interrupted by a Lean
build while extending the proof and does not enter the ranking.

```sh
# From the root, with the parent README's two inputs
scripts/check-proof.py FormLang/Experiments/MyersCorridor.lean
for file in levenshtein-words.txt input.txt; do
  taskset -c 3 experiments/levenshtein/run.sh "$file" --corridor
  taskset -c 3 experiments/levenshtein/run.sh "$file" --gap
done
```
