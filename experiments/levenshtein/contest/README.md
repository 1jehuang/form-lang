# Form x86! entry for lev-v1

This retired independent-pair challenge uses the archived `v1/` practice kit.
For the active 72-word workload use [matrix](matrix/README.md). From the
repository root, with the public `cases.py` and `reference.cpp` in one directory:

```sh
mkdir -p .lake/contest
experiments/levenshtein/contest/build.sh .lake/contest/solution
taskset -c 3 python3 experiments/levenshtein/contest/bench.py .lake/contest/solution --public-dir /path/to/public --runs 7
```

The build emits `solution.lean` (single Form source), `solution.s` and a static
`solution` ELF. Build requirements: the FormLang checkout with Lake and GNU
assembler/linker. Runtime: Linux x86-64 with BMI1 and POPCNT. No Rust or libc.

After equal-end trimming, the generated code tries an eight-edit wavefront
when lengths and remaining work justify it, then falls back to exact Myers.
The lower estimated block-step direction wins. The complemented horizontal
carry encoding makes the vertical update three BMI1 ANDN instructions. Four
specializations eliminate dead boundary loads/stores. Validation is empirical,
not an end-to-end proof of emitted code.

## Public practice observations (Core Ultra X9 388H, CPU 3)

12 alternating-order trials comparing Form variants, geometric mean of
category median time ratios to the first generated solution:

| Variant | Relative speed |
|---|---:|
| Initial four loops | 1.000× |
| Add wavefront | 1.320× |
| Also use asymmetric encoding (selected) | 1.616× |
| Also unroll SSE profile clear (rejected) | 1.602× |

A separate seven-run comparison against the public reference measured 37.878×
geometric mean across the eight public categories. All 1,942 practice pairs
and 586 extra pairs matched. Timings include pipe I/O after READY. Local
results do not establish an official score or a private-seed ranking.
