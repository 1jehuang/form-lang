# UTF-8 validation: Form x86! vs simdutf

Run `CPU=3 experiments/utf8/run.sh` on x86-64 Linux with AVX2, Lake,
GCC (C++20), curl and taskset. Pick an allowed logical CPU. First run downloads
SHA-256 pinned simdutf v9.5.1 amalgamated sources into `.lake/utf8`.
`experiments/utf8/run.sh --search` measures 20 combinations of ASCII group
count (2,3,4,6,8) and vector unrolling (1,2,4,8), then runs the selected default.
Each candidate is checked before timing. This is CPU schedule search, not GPU
synthesis. The default uses three 128-byte ASCII groups and four 32-byte steps.

Both functions return a boolean for the same byte slice. The Form emitter
aligns the ASCII scan after testing the first vector. It uses the three-nibble
lookup method from simdutf's `check_special_cases`, with reordered error bits.
Instead of building previous-byte vectors with cross-lane shuffles, four
overlapping loads provide the current byte and three predecessors. The code
uses two unsigned saturating subtractions for continuation obligations and
reduces errors with bitwise operations. First and last windows use zeroed
System V red-zone storage. The trailing zero detects unfinished sequences.

## Observed performance

Core Ultra X9 388H, logical CPU 3, GCC 16, simdutf haswell. Five fresh processes
after tuning, same synthetic fixtures used for tuning. Each row gives medians
of the five per-process GB/s and range of paired throughput ratios. See
[results.txt](results.txt) for all observations.

| 1 MiB fixture | Form | simdutf | Form / simdutf |
|---|---:|---:|---:|
| ASCII | 171.74 | 136.03 | 1.26–1.27x |
| Latin | 33.64 | 26.93 | 1.24–1.26x |
| CJK | 33.55 | 26.87 | 1.23–1.25x |
| Emoji | 33.83 | 26.93 | 1.25–1.27x |
| Mixed | 33.56 | 26.88 | 1.24–1.26x |
| Invalid-last | 33.59 | 26.85 | 1.25–1.25x |

Each process checks both validators against an independent decoder on all
65,536 byte pairs at eight offsets with fixed surrounding bytes, seeded
truncations and mutations, and protected-page boundaries at lengths 0–2112.
Timed fixtures are checked too. Each time is the median throughput of 16
batches of 64 calls in alternating order. Invalid-last replaces the last byte
of Mixed with FF. These are warm-buffer decimal GB/s, not DRAM bandwidth,
short-message results, early-error measurements, or general speed guarantees.

## What Lean checks

Run `lake build FormLang.Experiments.Utf8Lane FormLang.Experiments.Utf8Reads`.
Theorems live under `FormLang/Experiments/Utf8*.lean`.

* `Lookup.valid_iff`: for arbitrary byte lists, the lane error fold with a
  zero sentinel accepts exactly the RFC 3629 byte grammar. Uses the same
  packed lookup constants as the emitter, with the saturating sign mask.
* `Utf8Min.minimum` and `attainable`: eight bits are necessary and sufficient
  for three AND-combined nibble tables preserving nonzero and the dedicated
  two-continuations bit. Eight mutually incompatible witnesses force this.
* `Utf8Min.lookup_minimum`: all three nibble sources must be read by a fixed
  schedule with no other input access, even for the nonzero decision.
* `Lookup.no_three` and `four`: the exact accumulator update from three table
  outputs, a carry mask and prior error byte takes four binary Boolean gates
  among AND/OR/XOR/ANDNOT with free zero/ones and arbitrary reuse. The finite
  certificate checks all three-gate wirings against seven separating inputs.
* `Reads.covers`, `lower`, `tight`: every valid n-byte input requires inspecting
  n distinct bytes in the adaptive byte-query model. A separate witness reads
  each once. Overlapping native loads do not minimize total bytes transferred.

These optima are not additive. The assembler, ABI, memory accesses, vector
loop and correspondence of machine code to the mathematical fold are tested,
not proved. No minimum whole-program instruction or cycle count is claimed.

## Second tuning pass and ball race

A further local screen covered 50 Unicode schedules (unaligned or four
alignment targets, unroll 2–6, overlapping loads vs cross-lane reconstruction)
and 66 ASCII combinations of batch size, accumulator count and reduction order.
The 384-byte ASCII batches led the screen. Two ABBA blocks confirmed that
realigning the Unicode loop improved mixed throughput relative to the paired
simdutf control (about 1.15x to 1.25x). The first vector is checked before
re-entering at an already checked suffix. Rechecking the same local windows
cannot clear errors. Keep four bytes of readable history for the tail, skipping
realignment if the required overlap exceeds 28 bytes. These are empirical
choices, not an exhaustive search over algorithms or machine code.

`python3 experiments/utf8/video.py ~/Videos/Form-UTF8-Balls.mp4` requires
Pillow, fontconfig, Liberation Mono and ffmpeg. The race uses `results.txt`
for both Form Super and simdutf. `standard.txt` is the original Form AVX2
kernel and scalar tail from dd0da76 rerun separately with the same current
harness immediately after each Super process. Ball periods are derived from
1 MiB divided by median throughput, slowed by 18,000 for every lane.
