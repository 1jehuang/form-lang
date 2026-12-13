# Three Form Levenshtein kernels

From the checkout root on x86-64 Linux with AVX2, POPCNT, Lean/Lake and GCC:

```sh
rev=48fce55eef1aab3d88cbc969ae0824d6fca31fcc
for file in levenshtein-words.txt input.txt; do
  curl -fsSL "https://raw.githubusercontent.com/bddicken/languages/$rev/levenshtein/$file" -o "$file"
  taskset -c 3 experiments/levenshtein/run.sh "$file"
done
```

Pick an available core instead of 3 as necessary. The runner also accepts a
custom file with at least two whitespace-separated byte strings. Use benchmark-sized
inputs (lengths and distances fit `int`, pair lists and scratch fit in memory).

These are **local unrestricted** comparisons. Neither fixture is confirmed to be
the social-media chart input. The pinned upstream `levenshtein/README.md`
requires Wagner-Fischer and prescribes allocation behavior. The Myers entries
are not submissions under those rules. We treat the legacy `input.txt` as 88
words and compute each unordered pair once, not two ordered calls.

## Observed medians in ms

Core Ultra X9 388H, CPU 3, g++ -O3 -mavx2 -mpopcnt, one thread:

| Kernel | 72 words | 88 words |
|---|---:|---:|
| C++ scalar DP | 102.96 | 512.37 |
| Sys | 171.99 | 874.88 |
| asm! | 167.39 | 795.02 |
| C++ AVX2 Myers | 1.67 | 7.01 |
| x86! AVX2 Myers | 1.19 | 4.77 |

One warmup per implementation, then 5 scalar or 31 vector samples in fixed
order. Input parsing and stable length sorting are outside timing. Each timed
call constructs the full triangular output, including scratch allocation,
pattern conversion or profile construction, and pair traversal in C++. Every
output is compared outside timing with the scalar DP reference, not just the
sum (2,556 pairs sum to 554,324 and 3,828 sum to 1,454,164). Startup tests also
exercise empty, duplicate, binary and multi-block inputs and partial batches.

`FormLang/Experiments/Levenshtein.lean` emits the hot loops. `same_code` proves
that Sys and asm! produce identical portable row instructions. Both go through
`Backend.X64.object`. Timing differences between them are not evidence of a
surface overhead. Neither algorithm correctness nor native equivalence is proved.

The experimental `x86!` macro renders Intel syntax directly for the assembler,
not the portable ISA. The native and C++ intrinsics variants both run Myers on
four patterns per vector, carrying horizontal differences across 64-bit blocks.
The native version additionally interleaves two equal-length texts when possible
so the processor can overlap independent chains. This compares implementations,
not language speed. The C++ baseline is local, not the chart's source.
