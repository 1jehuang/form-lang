# Stacked Rust vs Form, separate head-to-head

Supply the reviewed Rust snippet (from `//! All-pairs` to the final brace) as
`original.rs`. Its normalized digest is checked in `avx2.py`. The supplied
source isn't redistributed. Use x86-64 Linux, Rust 2021 edition, GCC, Lean,
Python, taskset and bubblewrap (tested with `/usr/lib` and `/lib64` linked to
it). The executable runs in a new network namespace with read-only inputs.

```sh
# Here, with the pinned bddicken/languages fixtures used in ../README.md
src="$JCODE_SCRATCH_DIR/stack-lev/original.rs"
a="$JCODE_SCRATCH_DIR/lev3/levenshtein-words.txt"
b="$JCODE_SCRATCH_DIR/lev3/input.txt"
taskset -c 3 ./run.sh avx2 "$src" "$a" "$b" "$a" "$b" "$a" "$b"
# Only on a CPU supporting the source's AVX-512 feature set:
taskset -c 3 ./run.sh original "$src" "$a" "$b"
```

The unmodified source compiled with rustc 1.99.1 targeting `icelake-server`
but was not run. The X9 388H lacks AVX-512 (native gate exits 77). The port
uses four rather than eight lanes, replaces ternary logic, shifts, masks and
popcounts, and uses scalar alphabet translation and AVX2 byte comparison.
These timings **cannot predict the AVX-512 result**. No main leaderboard change.

Wall time in ms, median of three interleaved 51-call medians per fixture on
CPU 3. See `results.txt` for individual medians and thread CPU time. Clock
speeds and host load varied. Compare within each trial, not to old runs.

| Implementation | 72 words | 88 words |
|---|---:|---:|
| Form optimized | 0.5728 | 2.3662 |
| Stacked Rust AVX2 port | 0.6031 | 2.8888 |
| Form Myers without repeated-byte or suffix shortcuts | 0.6550 | 2.7308 |

`compare.cpp` reuses the Form driver at e9edbbf. Warmed per-thread Rust
scratch is retained. Input parsing, length sorting, preparing C pointers,
checking and freeing output are not timed. The Rust C API scans NUL-terminated
strings and returns `long` values; Form receives C++ strings and returns `int`.
Every result is compared against scalar DP with the two triangular orders
reconciled. Edge cases include empty, repeated, non-ASCII and block-boundary
strings plus scalar fallback lengths. These checks are not a memory-safety proof.
