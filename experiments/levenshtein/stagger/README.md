# Interleaving unequal lengths

For four sorted text lengths a ≤ b ≤ c ≤ d, a single-block sweep runs four
streams for a iterations, three for b−a, two for c−b and one for d−c.
Ties skip a phase. The longest stream is first in the register file. Each
phase drops the last live register pair, which stays untouched until the
shared store epilogue. No padding, reads past an endpoint or repeats are
required. The C++ driver reverses the four result slots and uses each text's
own length to decode its vertical differences. This only applies to one-block
patterns with no external carry traffic. Equal-length quads keep their original
loop. The heuristic requires d ≤ 2a and does not split the next equal run.

`Stagger.endpoints` and `Stagger.resume` in `MyersFused.lean` prove the phase
arithmetic and the state-fold identity, not the emitted machine code. The
runner compares text sections and tests ties on 16/32/64-bit lanes across
all three surfaces. `check.sh` additionally places four differently sized
texts immediately before unreadable pages on Linux and compares 7,200 final
state pairs, including empty texts. The gap trace includes every phase guard,
verifies equal vector work per lane width, and counts one invocation per quad.

```sh
# From the repository root, with the two inputs in the parent README
scripts/check-proof.py FormLang/Experiments/MyersFused.lean
cd experiments/levenshtein
stagger/check.sh
taskset -c 3 stagger/check.sh --cycles ../../levenshtein-words.txt ../../input.txt
taskset -c 3 ./run.sh ../../levenshtein-words.txt --stagger
```

CPU 2 screening compared the original driver with length ratios 2, 4 and 10.
Ratio 2 reduced cycles from 792,582 to 767,617 on 72 words. Ratios 4 and 10
were around 777k. The integrated CPU 3 [counter replay](cycles.txt) takes the
median of ten 31-call averages per side in five ABBA blocks. It includes
scalar-reference comparison, unlike the independent wall timer.

| Input | Equal-only cycles | Staggered cycles | Reduction |
|---|---:|---:|---:|
| 72 | 791,346.5 | 767,341 | 3.03% |
| 88 | 3,591,670 | 3,566,580 | 0.70% |

CPU 3 matched session `1bddc5d736fb4a3db3ee6dcff7d22bbe` reduced 72-word
wall time from 0.24112 to 0.23314 ms (median of eight 51-call medians per
side). All four ABBA blocks favored staggering. The separate full ranking
`82623e85f424469f8c385af3e8e1d796` measured 0.2783 ms for its fastest Form
entry. It did **not** beat the 0.2638 ms record. A separate 88-word timing
run was slower, 1.91365 to 1.95094 ms. Do not infer an 88-word latency win.
On the primary fixture, 26 staggered invocations handle 8,900 steps and the
overall call count falls from 182 to 117. Total vector steps remain 151,941.
