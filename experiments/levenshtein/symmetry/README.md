# Cyclic schedules for equal-length suffixes

`run.sh` substitutes a comparison main in a temporary copy of `../bench.cpp`. It keeps unary handling,
DP partitioning, prefix sweeps and the generated Form kernels unchanged. At a
batch boundary with exactly `8s+1` equal-length words left (`1 <= s <= 4`),
the candidate switches to a cyclic tournament. At rotation `r`, patterns at
`r + {0,s,2s,3s}` meet texts at `r + {3s+1,...,4s}` modulo `8s+1`. Every
forward difference from 1 through `4s` occurs once per rotation. Rotating by
`s` visits every start, so every unordered pair occurs exactly once. Three of
four patterns survive each rotation. We clear the outgoing lane by walking its
old bytes before filling its replacement. This builds `n+3` pattern lanes
rather than `4n`, but also costs `n-1` lane clears.

Run from the repository root after building `FormLang.Experiments.MyersFused`:

```sh
d=$(mktemp -d "$JCODE_SCRATCH_DIR/emit.XXXXXXXX")
lake env lean --run experiments/levenshtein/Emit.lean "$d"
taskset -c 2 experiments/levenshtein/symmetry/run.sh "$d" words legacy legacy words
```

Historical two-way run on Intel Core Ultra X9 388H, CPU 2, GCC 16.2.1, AVX2. Each entry is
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

## Optimality certificates

The proofs optimize different costs, not wall time across all algorithms.
From the repository root:

```sh
lake build FormLang.Experiments.Myers{Reads,State,Cover,Gates}
scripts/check-proof.py FormLang/Experiments/Myers{Reads,State,Cover,Gates}.lean
python3 experiments/levenshtein/symmetry/cover.py
```

* `MyersReads.tight`: worst-case 2n byte queries for adaptive deterministic
  trees on two n-byte inputs. A skipped byte on equal inputs could change
  without changing the answer path. Reading both once suffices because
  computation is free in this model.
* `MyersState.save_injective`: saved state after the first string distinguishes
  all length-n byte strings when the algorithm cannot revisit it. A fixed-width
  state thus requires at least 8n bits by counting. This is not a working
  memory bound if both strings remain available.
* `MyersGates.no_five`, `not_free`, `six`: six Boolean gates are necessary
  and sufficient after the specified AND and lane-add prefix, even allowing
  arbitrary shared intermediates, free E OR M and ignoring rows where P and M
  overlap. The sum is an independent bit. Gate choices are AND, OR, XOR and
  ANDNOT. This does not exclude another prefix, encoding or ISA.
* `MyersCover.ring9`, `ring25`, `ring33`: Lean checks the logical pair
  bitmaps and sweep counts. With 36, 300 and 528 pairs, at most four answers
  per sweep implies 9, 75 and 132 sweeps are optimal per block. This requires
  explicit pair coverage and excludes shortcuts inferring multiple distances.
  The proof checks the mathematical schedule, not C++ lane updates.
* For nine words, three calls of up to four patterns by four texts must use
  all twelve text slots. If any call were short, move it first, transpose if
  needed, pad the short side to three and relabel those words 0,1,2.
  `no_short_call` rules out this normalized case. `triangular` witnesses the
  three-call cover. The symmetry reduction is by hand. The few seconds of
  SAT checking cover 45 arbitrary membership bits. `cover.py` independently
  finds a minimum of 12 sweeps with two or three profiles even if profiles
  can be used repeatedly.

## Joint-update measurements

The runner compares disabled, forced and automatic policies in rotating order,
80 timed calls each after warmup, with pairwise checks. At a planned batch
boundary, automatic mode accepts only equal-length suffixes of 25 or 33
strings of at least 512 bytes, with four-stream capacity. This threshold is
a heuristic. The parallel harness retains its separate scheduler.

| Words | Triangular ms | Forced ring ms | Automatic ms |
|---:|---:|---:|---:|
|72|0.593373|0.668883|0.593374|
|88|2.38126|2.19654|2.19653|
|88|2.04061|1.88251|1.88214|
|72|0.567657|0.638677|0.567400|

The 25-word suffix drops from 84 to 75 vector sweeps per block. Both 88-word
comparisons saved about 7.8%. The nine-word ring loses stream parallelism.
From this directory `python3 race.py measurements.txt output.mp4` renders the
larger-input comparison separately from the 72-word leaderboard.
