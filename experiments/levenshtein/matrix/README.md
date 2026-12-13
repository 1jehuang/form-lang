# Local Levenshtein comparison

## [Full leaderboard, including all Form trials](ALL-RUNS.md)

After the setup below, run the matrix, batch comparison and mask search
sequentially on a single CPU. This extended run needs an OpenCL GPU for
candidate screening and `uv` for the search dependencies. All edit distances
are timed on CPU. Progress goes to stderr and the report goes to stdout.
The full run also appends a [resource-gap diagnostic](../gap/README.md) from
the same native objects. History-only replay below returns the ranking only.

```sh
# From experiments/levenshtein/matrix
./all.sh "$cache/languages" "$cache/tools" 3 > my-run.md
# Rebuild the checked-in report without running benchmarks:
python3 leaderboard.py 82623e85f424469f8c385af3e8e1d796
```

The [video archive](FORM-RACE.md) automatically saves each new record or validated
mixed-stream scheduling improvement. The paired control is a separate session so its
timings never enter the main ranking.

The report keeps every timing group, even when the same kernel is retested.
It rejects incomplete sessions and mixed CPUs or inputs. The older snapshot
below is a different session and is not pooled into the new ranking.

## Automatic [run history](../history.jsonl)

From the repo root, label an iteration and view the chronological report:

```sh
LEV_NOTE='Retest planned batches' taskset -c 1 experiments/levenshtein/run.sh levenshtein-words.txt
python3 experiments/levenshtein/lev_history.py
```

`run.sh`, `matrix/compare.py`, `search.py` and `xh.py` append one JSON line
per completed timing group or GPU launch, including slower results, every
mask variant and retest. Matrix skips and row failures are also logged.
Rows from the same invocation share a run ID. No raw input text is stored.
`LEV_NOTE` defaults to the Git subject. `*` marks a dirty source tree.
Commit the appended lines alongside each optimization. Set `LEV_HISTORY`
to a separate file for throwaway tests. Earlier milestones below predate
automatic logging and are not reconstructed as individual measurements.

Savings are `(baseline − current) / baseline`, compared with the preceding
and first logged medians matching input digest, CPU model and affinity,
protocol, implementation, sample count, variant and phase. Negative values
are regressions. CPU load and clock speed can still vary. GPU screening times
are separate from CPU results. Proof fields describe scope, not a fresh Lean
check. The ranking below is a snapshot, not a rolling best-of table.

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
needs Python 3, Node, Deno, Swift, Cargo/rustc, GCC/G++, Clang 21, taskset and the Form toolchain.
The `Rust` selector builds the independent `Rust (edlib)` row from the locked
`rust-public/` manifest. Set `CARGO` to the Cargo executable if necessary. To reuse an existing build of the same scorer, set `LEV_RUST_BINARY` to its absolute path. The latest run used this path and logged the SHA-256 digest.
Pass optional row names such as `'LLVM IR' 'ASM AVX-512' Form` to limit timed runs
(`Form` includes all eight rows from the native harness). Builds still require
all compilers. The container runs without networking with read-only inputs.

## What this compares

All rows process the same length-sorted 72 ASCII strings, 2,556 unordered
pairs, checksum 554,324. Timings include constructing the distance list but
not input loading, sorting, startup, compilation or checksum. No scaling.
This is not the original chart or an official ranking. Different algorithms,
compiler flags, allocation strategies and JIT warmup all affect the results.

* The Form, Zig and C++ AVX2 rows, Rust (edlib), LLVM IR and AVX-512 use bit-parallel Myers.
  Other timed entries use Wagner-Fischer DP.
  C++ and scalar x86-64 are local baselines, not recovered chart sources.
  See the parent README for the eight native harness rows. Each is checked
  pairwise and timed 5 times for scalar, 31 for C++ SIMD and 33 interleaved calls per Form SIMD surface after a warmup.
* Thirteen additional entries use the pinned upstream kernels. C and
  Swift use three launches of their upstream 1 ms warmup / 1 ms measurement
  harness, checked for one measured iteration per launch. Other entries use
  one warmup followed by three samples in-process. Each reported sum is
  checked. Legacy ordered-pair drivers are replaced, not timed as-is.
* `Rust (edlib)` uses [rust-edlib 0.7.1](https://crates.io/crates/rust-edlib/0.7.1)
  without changes. `distance_with_hint` gets the longer input length, a general
  upper bound, **not** the answer or a cutoff. This is portable bit-parallel
  code, not the local AVX2 port. No Form shortcuts, batching or assembly are
  shared. All 2,556 calls and result materialization are timed. Each of 33
  samples after a warmup is checked pairwise against scalar DP. Historical
  `Rust` and `Rust AVX2 Myers` entries remain scalar and Form-derived respectively.
* Objective-C uses the existing copy fallback in place of Apple's direct
  CoreFoundation pointer access. PHP uses CLI OPcache off or tracing JIT.
  Node, Deno, Bun and the Bun executable run the same JS kernel.
* Mk 0.12.0 uses local implementations, not the original chart sources.
  `distance.mk` specializes to the pinned fixture size. The scalar version
  updates one row. SIMD packs up to 16 patterns into u16 lanes and reads
  each lane at the actual pattern length. Both include scratch initialization
  and use one warmup and three measured samples. `objdump` confirmed YMM
  `vpminuw` instructions in the release binary.
* `Zig AVX2 Myers` is the local `zig_simd.zig` kernel (Zig 0.14.1,
  `-O ReleaseFast -mcpu=x86_64_v3`). It uses the same `vectors.cpp`
  single-stream driver, three timed calls after a warmup, and pairwise DP
  verification as LLVM IR. It does not use the Form hybrid shortcuts. `Zig`
  remains the scalar upstream kernel. Select both with `./compare.py
  "$cache/languages" "$cache/tools" 3 Zig 'Zig AVX2 Myers'`.
* `myers.ll` and `wide.S` are local four- and eight-lane kernels respectively,
  not the original Gist. `vectors.cpp` builds the profiles, computes block
  carries and checks every pair against the upstream C reference. One warmup,
  then three samples. Unlike Form's optimized path, these use fixed batch
  sizes and one text stream. AVX-512F is checked before calling the wide
  kernel. On this laptop it assembled but did not execute. The four-lane
  AVX2 test instance of the same assembly macro passed differential tests.
* No Blood compiler release or matching benchmark source was found at
  `anomalyco/blood`. Its row is shown as unavailable, never estimated.
  The second screenshot reports Blood 304.9 ms and AVX-512 ~8.23 ms
  (scaled to C). Neither number is a measurement on this machine.

## Historical medians before Sys and asm! SIMD, Core Ultra X9 388H, CPU 3

| Implementation | Median ms |
|---|---:|
| Form x86! AVX2 Myers | 0.659 |
| C++ AVX2 Myers | 1.076 |
| LLVM IR | 1.305 |
| Mk SIMD | 9.106 |
| Objective-C | 28.878 |
| Rust | 47.050 |
| Mk scalar | 55.050 |
| Swift | 60.240 |
| C | 65.223 |
| scalar x86-64 | 68.108 |
| C++ scalar | 69.519 |
| Go | 90.905 |
| Zig | 105.047 |
| Form Sys | 111.554 |
| Form asm! | 113.501 |
| Bun compiled | 144.926 |
| Bun | 145.766 |
| Deno | 152.360 |
| Node | 221.248 |
| PHP JIT | 1021.695 |
| PHP | 2442.512 |
| Ruby | 4170.421 |
| Python | 5614.987 |
| Blood | compiler unavailable |
| ASM AVX-512 | CPU unsupported |

One sequential run on a shared machine. Times varied substantially with
system load, so rerun idle before drawing conclusions about rankings.
Versions observed: GCC 16.2.1,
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

### GPU search results (not CPU benchmark times)

The Intel Arc B390 screens candidate instruction sequences offline. The
leaderboard still times the actual CPU implementations, without GPU assistance.
OpenCL event times below exclude setup, transfer and host work.

| Expression | Candidate encodings dispatched | Survivors | GPU kernel time | Proved minimum |
|---|---:|---:|---:|---:|
| Boolean mask | 62,500 | 8 | 23.3 µs | 3 gates |
| Myers Xh | 18,788,136 | 1 | 5.763 ms total | 4 gates |

For Xh, `(((e & p) + p) ^ p) | e`, the four launches cover 1–4 operations
with reuse of earlier results, two inputs, no constants, and AND, OR, XOR,
ANDNOT, wrapping ADD and SUB. The GPU prunes duplicate operand orders and dead
instructions, then rejects candidates that fail any low-nibble input pair.
Only the existing AND/ADD/XOR/OR sequence survived, so no new speedup is
claimed. [Lean](../../../FormLang/Experiments/MyersXh.lean) independently
proves that this sequence works for every 64-bit lane and that no three-op
program in this model can even match it on `e=305, p=83`. Neither minimum
implies optimal whole-loop latency or rules out sharing between expressions.

From the repo root, with an OpenCL GPU and driver:

```sh
uv run --script experiments/levenshtein/xh.py
scripts/check-proof.py FormLang/Experiments/MyersXh.lean
```

### Xh search engine: compact survivor IDs

On the Arc B390, ten alternating warm trials per version after two warmups
per version, all four sizes combined, compared with the dense output in
`251ccbe`. Median host dispatch through decoded ID lists fell from 42.62 ms
to 3.74 ms (11.4×). Median summed kernel times were 2.78 and 2.77 ms.
The largest readback dropped from 18,662,400 bytes to 260 bytes, removing
the host array scan. Both returned only ID 15159132 every time. These
measurements exclude initialization, compilation, history writes and CPU
benchmarking. They do not measure the speed of Levenshtein itself.

## Independent Rust selection

The `rust-public` driver rotates unmodified public APIs. Run `all` for all
nine, or a comma-separated list for a smaller comparison. These are timings
for this fixture and machine, not claims about Rust generally. Six crates
were screened. In three finalist runs, the medians of the 33-call medians
were **2.065 ms** (rust-edlib with hint), 2.869 (strsimd), 3.035 (rust-edlib
without hint), 3.464 (RapidFuzz), 3.532 (RapidFuzz batch), 3.690 (dist-whitelist).
Both triple_accel APIs and editdistancek were slower in screening. Results
in the full matrix come from a fresh run, not the fastest screening sample.

```sh
# From experiments/levenshtein/matrix
RUSTFLAGS='-C target-cpu=native' cargo build --locked --release \
  --manifest-path rust-public/Cargo.toml --target-dir "$cache/public-target"
taskset -c 3 "$cache/public-target/release/rust-public-lev" \
  "$cache/languages/levenshtein/levenshtein-words.txt" all
./compare.py "$cache/languages" "$cache/tools" 3 Rust Form
```

## Form-derived Rust control (not in the leaderboard)

```sh
# In experiments/levenshtein/matrix on an AVX2 machine
rustc --edition=2021 -O -C target-cpu=native -C debug-assertions=yes --test rust_simd.rs -o "$cache/test-rust"
"$cache/test-rust"
```

The Rust kernel uses 16 × 16-bit, 8 × 32-bit, or 4 × 64-bit lanes, passing
horizontal differences between blocks for longer patterns. It stores the
complement of the positive vertical mask to shorten the update. It processes
up to four equal-length texts concurrently on one thread. On this laptop we
tried stream counts, compiler unroll thresholds, alternate mask expressions,
stream grouping and carry tiling. The chosen four-stream implementation with
complemented state is a measured contender, not a proof of global optimality.
The test covers empty and repeated inputs, raw binary bytes, partial batches,
stream tails and lengths around packed-lane and block boundaries.
