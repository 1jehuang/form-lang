# Mixed-length corridors

For a pattern of length m and a text of length n >= m, substitution and
insertion give cost at most n. Moving d cells below the diagonal requires
at least d deletions and n-m+d insertions. Thus it suffices to keep left
margin floor(m/2) and right margin n-ceil(m/2). For a shared batch use the
longest pattern for the left bound and shortest for the right. No retries
are needed. This is `MyersSkew.forward_tile_exact`; as with the equal-length
proof, it covers the masked DP, not the driver or emitted machine code.

The default uses this on nonfused complete groups with at least three
blocks and text length at least twice the longest pattern. `--gap` observed
164093 -> 162501 active vector steps on the 72-word fixture and 763613 ->
758837 on the 88-word fixture versus `07d3e60`. The full control is unchanged.
Both fixtures and binary tail tests passed on all three surfaces.

## Why not narrow the margins further?

For shared margins L,R, accept each lane only if its restricted result
is at most `gap + 2*min(L,R-gap) + 1`, with `gap=n-m` and `R>=gap`.
`MyersSkew.checked_tile` proves this sufficient. Otherwise replay the whole
batch. `race.py` sweeps percentage budgets on the previous driver (0 disables,
50 is safe, 40 through 20 enable trial/retry). The other concurrent weighted
planner experiment explores fixed directional bounds. Here the question is
whether a tighter **checked** budget is worth the replay risk.

```sh
scripts/check-proof.py FormLang/Experiments/MyersSkew.lean
taskset -c 3 python3 experiments/levenshtein/skew/race.py levenshtein-words.txt input.txt
HOLDOUT=1 taskset -c 3 python3 experiments/levenshtein/skew/race.py input.txt levenshtein-words.txt
```

CPU 3, median user cycles over ten 31-call groups including validation,
forward/reverse order. The holdout compiles each hot path separately in the
same binary. The original and 35% use the `07d3e60` driver as a base, the
last column uses the current driver loop. All share the same assembly.

| Input | Previous | 35% trial | Safe default |
|---|---:|---:|---:|
| 72 | 844906 | 835424 | 839048 |
| 88 | 3856245 | 3826695 | 3838070 |
| disjoint alphabets | 465125 | 569737 | 462378 |

35% won on both tuning fixtures but regressed by 22% on disjoint alphabets.
30% and below lost on both tuning fixtures. Keep the smaller reliable work
reduction. The full run was under contention and did not establish a new
wall-time record. No cycle or latency guarantee.
