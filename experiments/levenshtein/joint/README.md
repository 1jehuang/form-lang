# Joint horizontal update

Take `P = pv`, `M = mv`, `E = eq | hn` (just `eq` for first blocks),
`U = E & P` and the wrapping lane sum `S = P + U`. The baseline materializes
`X = (S ^ P) | E`, then computes `PH = M | ~(X | P)` and `MH = P & X`.
Instead, keep `U` live:

```
PH = M | (~S & ~(P | E))
MH = U | (~S & P)
```

At a bit where P is zero, X equals `S | E` and MH vanishes. Where P is
one, PH equals M and X equals `~S | E`. This holds for every sum bit,
without requiring valid edit states. Both versions take eight instructions
including U and S. The new schedule reuses the MH destination for U and
overwrites S after its last read, so carry extraction and register allocation
are unchanged.

`python3 experiments/levenshtein/joint/depth.py` checks a **bounded depth**
result. Allow unrestricted parallel AND, OR, XOR and ANDNOT with free zero
and ones. Give P, E, M at level zero, and S as a fourth independent bit at
level two. Only this fixed arithmetic prefix is available. Every node of a
DAG at depth at most d+1 is either already available, newly supplied, or a
gate on a pair at depth at most d. Closing the set of truth tables therefore
covers shared intermediates too. The sets through levels 0, 1, 2, 3 contain
5, 23, 177, 1010 tables respectively. Neither target is available by level
three. Both are attained at four, versus six for baseline PH and five for MH.
This is not a gate-count bound, a bound for different arithmetic or state
invariants, or a hardware cycle guarantee.

## Local native experiment

From the repo root using the [parent fixtures](../README.md) and CPU 4:

```sh
d=$(mktemp -d "${JCODE_SCRATCH_DIR:-$HOME}/joint.XXXXXXXX")
lake build FormLang.Experiments.MyersFused
lake env lean --run experiments/levenshtein/Emit.lean "$d"
g++ -std=c++20 -O3 -mavx2 -mpopcnt -c experiments/levenshtein/bench.cpp -o "$d/bench.o"
python3 experiments/levenshtein/joint/compare.py "$d" levenshtein-words.txt input.txt
```

`compare.py` rewrites all 60 horizontal updates in the native assembly,
including narrow lanes and multiple streams. It checks the emitted layout
and leaves the other surfaces alone. Variant 0 is the old X-based kernel.
Variants 1, 2, 3 order the same eight joint gates as specified in the script.
The emitter default may already be variant 1. The script accepts any of
the four layouts and reconstructs all four, including the variant 0 control.
The driver checks results against scalar DP for each timed call. This does
not imply that every assembly path ran on these inputs.

Local observation with the emitter and driver from `9489eb6`, Core Ultra X9
388H, GCC 16.2.1. Median of six `--native-only` medians (51 calls each),
three forward/reverse sweeps in milliseconds:

| fixture | 0 | 1 | 2 | 3 |
| --- | ---: | ---: | ---: | ---: |
| words (72) | 1.02361 | 0.97714 | 1.00830 | 1.00703 |
| legacy (88) | 4.86848 | 4.41513 | 4.63627 | 4.53018 |

Variant 1 had the lowest median on both. Treat ranking as tentative: for
example, legacy variant 1 individual medians ranged from 4.159 to 5.582 ms,
overlapping variant 0 (4.344 to 5.560 ms).

## In-process recheck on CPU 3

`taskset -c 3 uv run --script experiments/levenshtein/joint/retest.py levenshtein-words.txt input.txt`
links all four schedules into one worker and runs four forward/reverse
rounds. Each timing group has a warmup and 51 measured calls, with pairwise
DP checks. Median of eight medians in ms, before adopting variant 1:

| Words | Previous | Joint 1 | Joint 2 | Joint 3 |
|---|---:|---:|---:|---:|
| 72 | 0.4409 | 0.4207 | 0.4228 | 0.4217 |
| 88 | 2.1057 | 2.0927 | 2.0972 | 2.0819 |

Variant 1 reduced the 72-word median by 4.6%. The 88-word difference
was small relative to run-to-run variation. The six-group CPU 1 check
measured 0.6179 vs 0.6068 and 2.5353 vs 2.5414 respectively. No claim of
a reliable gain on 88 words. The integrated emitter uses variant 1 on all
three Form surfaces. Run `scripts/check-proof.py FormLang/Experiments/MyersJoint.lean`
for the identity supporting the rewrite.
