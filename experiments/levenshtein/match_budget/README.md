# When can we stop shrinking the diagonal corridor?

Two different stopping conditions: a mathematical barrier for **fixed masks**
and a measured loss for one way of beating that barrier. Neither says that
Levenshtein distance is globally optimal or that all adaptive methods fail.

## A tight restriction

[`MyersBarrier.sharp`](../../../FormLang/Experiments/MyersBarrier.lean) proves
that for every positive length `n`, keeping diagonal edges only at absolute
offset at most `r` gives the exact score on **all** length-`n` byte pairs iff
`r ≥ floor((n-1)/2)`. Axial moves are unrestricted. If a strictly cheaper
path than `n` exists it cannot afford to leave and return. Otherwise the
all-substitution path already suffices. This is for an unrounded band with
no fallback and no other information, not the smallest possible tile width.

For necessity take `n = 2k+1+p`. In suffix indexing the witness strings are
`a^k b c^k a^p` and `b c^k d^(k+p)`. Align the marker `b` and the entire `c`
run for a cost of at most `n-1`. If the marker edge is absent, all possible
matches lie in the rectangle `i < k+p ≤ j`. The induction invariant for the
restricted recurrence is `D(i,j) ≥ max(i,min(k+p,j))`, forcing cost at least
`n`. This argument uses only four symbols for arbitrary lengths.

`needs_retry_750` checks the actual tile geometry separately. With `k=374`,
`p=1`, the marker lies outside the 64-row tile extended by 345 columns.
The native witness reverses the words for forward indexing. Skipping validation
returns **750**, not **749**. Both fallback paths recover the complete scalar
answer table on all three Form surfaces. The incorrect variant only exists
inside the generated, untimed negative test.

## A valid escape that costs too much here

[`MyersMatchBudget.certified`](../../../FormLang/Experiments/MyersMatchBudget.lean)
uses `L`, the maximum number of matches in a monotone alignment (LCS length).
Given the restricted answer `U`, any true distance below it is at most `U-1`.
An equal-length path with `g` insertions and `g` deletions costs at least
`n+g-L`. So if `U+L ≤ n+r+1`, any strictly better path fits inside radius `r`.
That would contradict optimality within the band. Any upper bound on L also
works. The proof uses induction, not enumeration. The native LCS scan is
differentially checked, not formally verified.

The probe pins the driver at `07d3e60` and uses the checkout's Lean emitter.
Only the nine-word suffix changes. It reuses each equality profile, performs
a bit-parallel maximum-match scan in addition to the narrow edit sweep, and
retries at half width if neither certificate succeeds. No values are cached
between calls. The normal implementation remains unchanged.

```sh
# From repository root, with the 72-word fixture from the parent README
lake build FormLang.Experiments.MyersBarrier FormLang.Experiments.MyersMatchBudget
scripts/check-proof.py FormLang/Experiments/MyersBarrier.lean FormLang/Experiments/MyersMatchBudget.lean
taskset -c 3 python3 experiments/levenshtein/match_budget/probe.py levenshtein-words.txt levenshtein-words.txt
```

Core Ultra X9 388H, CPU 3, 72 words, 2,556 pairs. Each entry is the median of
eight group medians in milliseconds. Four forward/reverse rounds, one warmup
and 51 measured calls per group. Every output compared against scalar DP.
The LCS scan itself also passed 528 comparisons on random binary and byte
strings, repeated bytes and lengths straddling block boundaries.

| Trial radius | Pass 1 | Pass 2 |
|---|---:|---:|
| Adaptive 46%, no LCS | 0.36569 | 0.38262 |
| 15% + LCS | 0.51381 | 0.53711 |
| 18% + LCS | 0.51676 | 0.54073 |
| 20% + LCS | 0.51839 | 0.54203 |
| 22% + LCS | 0.50072 | 0.52592 |
| 25% + LCS | 0.50987 | 0.53363 |

[All timing groups](results.csv). Even the fastest alternative lost by
about 37% in both passes. Stop tuning this two-pass implementation. The next
useful question is whether an upper bound on matches can be obtained from
work the main algorithm already performs, without a second full sweep.
