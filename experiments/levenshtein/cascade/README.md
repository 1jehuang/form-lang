# Cascaded carry synthesis

Run from the repository root with the parent README fixtures. The race uses
Linux user-space perf hardware counters on one pinned core. Its output is
separate from the historical leaderboard.

```sh
python3 -B experiments/levenshtein/cascade/search.py
scripts/check-proof.py FormLang/Experiments/MyersCascade.lean
taskset -c 3 python3 experiments/levenshtein/cascade/race.py levenshtein-words.txt input.txt
taskset -c 3 python3 experiments/levenshtein/cascade/race.py --retest input.txt levenshtein-words.txt
```

## Can a dependent second scan start sooner?

Unlike `strips/`, allow the second ADD scan to consume the results of the
first. Use its shifted horizontal state A = not PH, B = MH, its class bit
X = match or negative vertical, and the next equality E. For every one of
these 12 possible rows (B implies A), derive the required outgoing negative
bit directly from the two-cell DP oracle with incoming second horizontal
delta 0 or -1. A positive delta acts like zero for this bit. The generator
checks that collapsing the original first-cell inputs gives consistent rows.

For ADD operands L,R the two outputs must be L AND R and L OR R. Closing
truth tables under AND/OR/XOR/ANDNOT with free constants gives 6, 36, 585
functions through depths 0, 1, 2. Exactly one unordered pair solves the
constraint at depth 2, none earlier. This is finite enumeration, not a
formal optimality proof. With Q = X AND NOT B, the pair is

```
P = A AND NOT Q
U = (A AND E) AND NOT Q
```

Rather than compute P and then U = P AND E serially, defer Q and A across
iterations, allowing the two ANDNOTs to run independently. This needs an
extra live register per stream and a move. The probe transforms 48 sites
(single, pair, triple and window loops). Quads and fused loops stay unchanged.
It reduced modeled depth but **lost** in matched runs.

## Shortcut adopted: recover the incoming carry using parity

For S = P + U, the carry-in vector is S XOR P XOR U. Since U = P AND E,
P XOR U = P AND NOT E can be prepared independently of the ADD. This
replaces three operations computing and doubling the negative mask with
two, saving one instruction at each of 46 final-block sites. Do not apply
to earlier blocks: the shifted result discards the high outgoing bit.
The independent fused loops are unchanged. `MyersCascade.lean` proves the
mask equality for arbitrary 16-, 32- and 64-bit operands. It does not prove
machine execution or timing. All three surfaces generated identical 10,849
byte text sections, and the old native source was reconstructed byte for byte.

## Local measurements

Core Ultra X9 388H CPU 3. Same process, four forward/reverse rounds. Below
are median cycles per call from eight 17-call groups **including** driver
validation and result destruction. Wall times use separate 51-call groups
with checking outside each timer. Every distance checked against scalar DP.

| deferred, parity | 72 cycles | 88 cycles |
|---|---:|---:|
| 0,0 previous | 981620 | 4763175 |
| 1,0 | 989587 | 4938035 |
| 0,1 integrated | 945607 | 4672670 |
| 1,1 | 957906 | 4844595 |

A separate reversed-link two-way run gave 979926 to 944810 and 4767115 to
4679015 cycles (3.6% and 1.8% less). Wall medians in that run were 0.28860
to 0.27407 and 1.37322 to 1.34371 ms. Wall times varied considerably between
runs, including an initial four-way 88-word wall-time loss. These are matched
local observations, not new leaderboard records or hardware guarantees.
