# Cyclic schedules for equal-length suffixes

`run.sh` edits a temporary copy of `../bench.cpp` only. It keeps unary handling,
DP partitioning, prefix sweeps and the generated Form kernels unchanged. At a
batch boundary with exactly `8s+1` equal-length words left (`1 <= s <= 4`),
the candidate switches to a cyclic tournament. At rotation `r`, patterns at
`r + {0,s,2s,3s}` meet texts at `r + {3s+1,...,4s}` modulo `8s+1`. Every
forward difference from 1 through `4s` occurs once per rotation. Rotating by
`s` visits every start, so every unordered pair occurs exactly once. Three of
four patterns survive each rotation. We clear the outgoing lane by walking its
old bytes before filling its replacement. This builds `n+3` pattern lanes
rather than `4n`, but also costs `n-1` lane clears.

Run from the repository root after building `FormLang.Experiments.MyersSimd`:

```sh
d=$(mktemp -d "$JCODE_SCRATCH_DIR/emit.XXXXXXXX")
lake env lean --run experiments/levenshtein/Emit.lean "$d"
taskset -c 2 experiments/levenshtein/symmetry/run.sh "$d" words legacy legacy words
```

Observed on Intel Core Ultra X9 388H, CPU 2, GCC 16.2.1, AVX2. Each entry is
the median of 80 whole-hybrid runs in ms, alternating order after warmup.
Every output was checked against the scalar reference, including a separate
matrix of all four suffix sizes at lengths 63, 64, 65, 128 and 129.

|input (SHA256 prefix)|pairs|750-byte suffix|baseline ms|cyclic ms|
|---|---:|---:|---:|---:|
|words (`d56994d755a1`)|2556|9|0.6163|0.7464|
|legacy (`41052e433aec`)|3828|25|2.5459|2.4175|
|legacy|3828|25|2.5344|2.4119|
|words|2556|9|0.5921|0.7156|

Suffix-only work in SIMD byte-steps (texts × 750 bytes × 12 blocks) drops
from 108,000 to 81,000 on words and 756,000 to 675,000 on legacy. The baseline
uses 2 and 6 profiles respectively, all quad calls. The cyclic candidate uses
9 single calls or 25 triple calls per block. Fewer steps do not compensate for
lost stream parallelism on words (+21% time). Legacy improved by about 5% on
this host. These observations are not a general timing guarantee.

For comparison, synthetic sets containing only 750-byte lowercase words
(Python `Random(291).choices(ascii_lowercase, k=750)` per word, successive
sets of 17 then 33) gave 0.9146 → 0.9578 ms for pairs of streams and
3.3407 → 3.0326 ms for quads. Thus only the triple and quad schedules
look promising for long equal-length groups here.
