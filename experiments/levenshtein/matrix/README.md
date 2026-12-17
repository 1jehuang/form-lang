# Compare local Levenshtein implementations

[ALL-RUNS.md](ALL-RUNS.md) is a historical session and renderer input,
not an official ranking. Rebuild just its ranking from [history](../history.jsonl)
without installing benchmark tools:

```sh
cd experiments/levenshtein/matrix &&
python3 leaderboard.py 14e9ec22f10c437989f3783a5e456ae1
```

On Core Ultra X9 388H CPU 3, the three Form AVX2 medians were
0.1933–0.1935 ms, C++ AVX2 0.9420 ms and independent Rust 1.8314 ms.
The combined ranking includes repeated trials, not additional languages.
Only compare like protocols within a session. Algorithms, drivers, JITs,
allocation and clock rates differ. See [native controls](../README.md)
and the separate [release contracts](../../../docs/LEVENSHTEIN-RELEASE.md).

## Run a new session

Use the native prerequisites plus Git, Docker, npm, uv, curl, sha256sum,
tar, Node, Deno, Swift, Cargo/rustc and Clang (tested with 21). Run the
following in `experiments/levenshtein/matrix` with an allowed CPU:

```sh
cache="$HOME/.cache/form-lev"
./setup.sh "$cache"
./compare.py "$cache/languages" "$cache/tools" 3 Rust Form
./compare.py "$cache/languages" "$cache/tools" 3
# Extended session, requires an OpenCL GPU and video tools below:
./all.sh "$cache/languages" "$cache/tools" 3 > "$cache/my-run.md"
```

[Setup](setup.sh) fetches `bddicken/languages` at
`48fce55eef1aab3d88cbc969ae0824d6fca31fcc`, installs Zig 0.14.1, Mk 0.12.0
and Bun 1.4.5 in the cache and builds `form-lev-tools:24.04`. Go, GNUstep
Objective-C, PHP and Ruby run in Docker with networking off and read-only
inputs. Host builds and other rows are **not sandboxed**. Use trusted code.
Selectors restrict timing, not all builds. `Form` runs the eight native rows.

[compare.py](compare.py) checks the fixture hash and uses the 72 ASCII
strings sorted by length. Timers include producing the 2,556 unordered
results, not compilation, loading, sorting, startup or checks. No scaling.

* Upstream kernels use local unordered-pair drivers where needed. C and
  Swift use three launches of the upstream 1 ms warmup/measurement harness,
  one measured iteration each. Most other rows use a warmup and three
  samples with checksum 554,324. Mk's local scalar and u16 SIMD dynamic
  programs specialize to this fixture. GNUstep uses the copy fallback.
* [vectors.cpp](vectors.cpp) checks local Zig AVX2, LLVM IR and wide assembly
  against C pairwise. These single-stream Myers kernels lack Form's hybrid
  shortcuts. Plain Zig is upstream scalar. AVX-512F unavailable means skipped,
  not extrapolated from the narrow macro test. Blood has no timed row.
* `Rust` selects unmodified rust-edlib 0.7.1 with the longer length as an
  upper-bound hint, not a cutoff. All 33 measured outputs match scalar DP
  pairwise or the run fails. Set `CARGO` or supply a trusted scorer via
  `LEV_RUST_BINARY` (absolute path, digest logged). The [finalist screen](rust-public/finalists.csv)
  favored this API at 2.065 ms across three 33-call medians. Matrix timings
  are fresh, not selected from that screen.

```sh
RUSTFLAGS='-C target-cpu=native' cargo build --locked --release \
  --manifest-path rust-public/Cargo.toml --target-dir "$cache/public-target"
taskset -c 3 "$cache/public-target/release/rust-public-lev" \
  "$cache/languages/levenshtein/levenshtein-words.txt" all
# Separate Form-derived Rust control, not a leaderboard entry:
rustc --edition=2021 -O -C target-cpu=native -C debug-assertions=yes \
  --test rust_simd.rs -o "$cache/test-rust"
"$cache/test-rust"
```

## Replay and render

[all.sh](all.sh) runs the matrix, `--batches` and the historical mask search
on one CPU. GPU screening is excluded. Stdout includes the ranking and a
[resource report](../gap/README.md) from matching objects, stderr the IDs.
History replay rejects incomplete or mixed conditions and cannot recover the
trace. Keep `LEV_HISTORY` consistent across runs and retries.

```sh
python3 bounce.py race.mp4 --group both --speed 24
python3 archive_race.py RUN_ID --comparison CONTROL_ID
python3 test_archive_race.py
```

Rendering needs Pillow, fontconfig, Liberation Mono, FFmpeg/libx264 and
ffprobe. `all.sh` archives a new main Form AVX2 low for the same CPU model,
affinity and input under `~/Videos/Form-Levenshtein/` without overwriting.
Otherwise the separate `--slide` control must improve the median of eight
medians and win all four ABBA blocks. This is not a significance test.
Omit `--comparison` for a record-only retry.

`bounce.py` reads Super and non-Form rows from `ALL-RUNS.md`, regular rows
from [form-avx2.txt](form-avx2.txt) (`0a1cfa5`, CPU 3, two streams, original
masks, 102 rotating checked calls). Super changes more than masks. Use
`regular` or `super` to isolate lanes, omit `--speed` for real time. At 60 fps
read the labels, not ball positions. `--icons` takes a reference frame.
[Form artwork](form-solids.png) is cropped from `jcode-website`'s
`public/posters/solids.png` at `3834e4d`.

## Separate controls

From the **checkout root**, use the [two pinned inputs](../README.md).
None of these runs enter the single-core ranking.

```sh
p=experiments/levenshtein
OMP_NUM_THREADS=6 taskset -c 6-11 "$p/parallel/run.sh" levenshtein-words.txt input.txt
taskset -c 3 "$p/stacked/run.sh" avx2 original.rs levenshtein-words.txt input.txt
```

* [OpenMP](../parallel/run.sh) patches driver `04a5b08` in scratch. Use GNU
  patch, GCC OpenMP and distinct cores matching the team size. Large batches
  split into disjoint text tiles with private carries. Six warmed workers
  versus one on CPUs 6–11 gave 4.82×/5.36× (72/88, median of six 51-call
  medians), including planning, dispatch and synchronization.
* [Stacked Rust](../stacked/run.sh) needs bubblewrap and the reviewed
  external snippet from `//! All-pairs` through its final brace. The runner
  checks its digest and isolates execution with read-only inputs. `original`
  requires AVX-512F/BW/VBMI/VBMI2/VPOPCNTDQ (exit 77 if unavailable).
  [AVX2 port](../stacked/results.txt), CPU 3, driver `e9edbbf`: 0.6031/2.8888
  ms vs hybrid Form 0.5728/2.3662 and Myers-only 0.6550/2.7308. Rust keeps
  warm scratch and reads C strings. This does not predict AVX-512 timings.

## Public practice

Use only trusted external `cases.py` and `reference.cpp` kits. These local
harnesses execute them without isolation. Set `public` to the matrix kit
with archived independent-pair practice in `v1/`. Run from the checkout root:

```sh
p=experiments/levenshtein/contest
d=$(mktemp -d)
"$p/matrix/build.sh" "$d/matrix"
taskset -c 3 python3 "$p/matrix/practice.py" "$d/matrix" --public "$public" --runs 21
"$p/build.sh" "$d/solution"
taskset -c 3 python3 "$p/bench.py" "$d/solution" --public-dir "$public/v1" --runs 7
```

* [Matrix v3](../contest/matrix/matrix.cpp): after `READY`, one 9,979-byte
  read and one 10,224-byte write (2,556 little-endian u32 scores). Short
  transfers fail. Local socket timing includes I/O after `READY`, unlike
  trusted read-return to write-entry timing. Internal stderr includes parsing,
  sorting and remapping. `taskset -c 3 "$d/matrix" --warm < practice.bin > answers.bin`
  includes `READY` on stdout and reports only the 33-call kernel median ns on
  stderr. Pre-v3 sample 0 took 0.407 ms end to end in a separate run.
* [Retired v1](../contest/build.sh) emits Lean source, assembly and a static
  BMI1/POPCNT ELF without libc. It trims equal ends, tries an eight-edit
  wavefront and falls back to Myers. Seven CPU 3 runs gave 37.878× geometric
  mean over the public reference including pipe I/O. Neither harness proves
  native correctness or establishes an official score.
