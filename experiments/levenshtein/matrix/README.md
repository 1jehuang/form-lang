# Local Levenshtein comparison

From the checkout root on Linux x86-64 with AVX2 and POPCNT:

```sh
cd experiments/levenshtein/matrix
cache="$HOME/.cache/form-lev"
./setup.sh "$cache"
./compare.py "$cache/languages" "$cache/tools" 3
```

Replace 3 with an allowed CPU. Setup requires Git, Docker, npm, uv, curl, sha256sum and tar. It fetches
`bddicken/languages` revision `48fce55eef1aab3d88cbc969ae0824d6fca31fcc`,
installs Zig, Mk and Bun in the cache, and builds `form-lev-tools:24.04` for Go,
Objective-C/GNUstep, PHP and Ruby. No system package install. The host also
needs Python 3, Node, Deno, Swift, Cargo, GCC/G++, taskset and the Form toolchain.
Use a clean checkout: the runner builds and reuses the Rust release executable.
Pass optional row names such as `Node 'PHP JIT' Form` to limit timed runs
(`Form` includes all six rows from the native harness). Builds still require
all compilers. The container runs without networking with read-only inputs.

## What this compares

All rows process the same length-sorted 72 ASCII strings, 2,556 unordered
pairs, checksum 554,324. Timings include constructing the distance list but
not input loading, sorting, startup, compilation or checksum. No scaling.
This is not the original chart or an official ranking. Different algorithms,
compiler flags, allocation strategies and JIT warmup all affect the results.

* The two AVX2 rows use bit-parallel Myers. The others use Wagner-Fischer DP.
  C++ and scalar x86-64 are local baselines, not recovered chart sources.
  See the parent README for the six native harness rows. Each is checked
  pairwise and timed 5 times (31 for AVX2) after a warmup.
* Fourteen additional entries use the pinned upstream kernels. C, Rust and
  Swift use three launches of their upstream 1 ms warmup / 1 ms measurement
  harness, checked for one measured iteration per launch. Other entries use
  one warmup followed by three samples in-process. Each reported sum is
  checked. Legacy ordered-pair drivers are replaced, not timed as-is.
* Objective-C uses the existing copy fallback in place of Apple's direct
  CoreFoundation pointer access. PHP uses CLI OPcache off or tracing JIT.
  Node, Deno, Bun and the Bun executable run the same JS kernel.
* Mk 0.12.0 uses local implementations, not the original chart sources.
  `distance.mk` specializes to the pinned fixture size. The scalar version
  updates one row. SIMD packs up to 16 patterns into u16 lanes and reads
  each lane at the actual pattern length. Both include scratch initialization
  and use one warmup and three measured samples. `objdump` confirmed YMM
  `vpminuw` instructions in the release binary.
* Not measured: no Blood compiler release or matching benchmark source was
  found at `anomalyco/blood`. AVX-512 is unsupported on this CPU. No estimates
  or emulated timings are substituted.

## Observed medians, Core Ultra X9 388H, CPU 3

| Implementation | Median ms |
|---|---:|
| Form x86! AVX2 Myers | 1.051 |
| C++ AVX2 Myers | 1.661 |
| Mk SIMD | 13.756 |
| Objective-C | 43.265 |
| Rust | 76.220 |
| Mk scalar | 81.923 |
| C++ scalar | 88.626 |
| scalar x86-64 | 92.856 |
| Swift | 92.914 |
| C | 105.438 |
| Go | 125.470 |
| Zig | 149.360 |
| Form Sys | 151.142 |
| Form asm! | 151.240 |
| Deno | 202.502 |
| Node | 311.940 |
| Bun compiled | 349.357 |
| Bun | 354.627 |
| PHP JIT | 2604.138 |
| PHP | 5164.722 |
| Ruby | 5999.247 |
| Python | 15004.601 |

Original 20 rows from one sequential run, plus a separate two-row Mk run
on the same CPU. This was not an isolated machine. Some rows varied substantially
between runs (Python 8.20 s in a prior run versus 15.00 s here). Rerun idle
before drawing conclusions about rankings. Versions observed: GCC 16.2.1,
Rust 1.99.1, Swift 6.4.1, Zig 0.14.1, Go 1.22.2, Node 22.23.5, Deno 2.9.8,
Bun 1.4.5, PHP 8.3.6, Ruby 3.2.3, Python 3.14.10.

## Form x86! optimization history (CPU 1, separate from the ranking)

Same 72 words, scalar-checked outputs. Six alternating runs per variant,
51 samples each. Median of run medians, not the fastest individual run:

| AVX2 Myers mask variant | Median ms | Time saved vs original |
|---|---:|---:|
| Original `(0,0)` | 1.181 | 0% |
| Early XOR on second mask `(0,4)` | 1.034 | 12.4% |
| Early XOR on both masks `(4,4)` | 1.012 | 14.3% |

[Search and reproduction](../README.md#mask-superoptimization-after-the-timings-above).
Lean proves three gates are necessary and sufficient per isolated mask in the
specified Boolean model. The timings are observations, not optimality proofs.

### Batch planning, CPU 1

A subsequent paired run with both early XORs, same alternating protocol:

| Input | Fixed groups of four | Planned groups | Time saved |
|---|---:|---:|---:|
| 72 words | 1.076 ms | 0.894 ms | 16.9% |
| 88 words | 3.998 ms | 3.597 ms | 10.0% |

Run `taskset -c 1 experiments/levenshtein/run.sh FILE --batches` from the
checkout root. The shared C++ driver now chooses groups of 1–4 patterns for
both vector kernels, minimizing the number of vector byte updates over
contiguous partitions of the sorted patterns. This avoids padding a short
pattern batch up to the block count of a much longer neighbor. Planning is
timed. This comparison measures Form's native loop with two drivers, not a
change in instruction selection. The historical matrix predates planning.
