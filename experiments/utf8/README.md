# UTF-8 validation: Form x86! vs simdutf

Run `CPU=3 experiments/utf8/run.sh` on x86-64 Linux with AVX2, Lake,
GCC (C++20), curl and taskset. Pick an allowed logical CPU. First run downloads
SHA-256 pinned simdutf v9.5.1 amalgamated sources into `.lake/utf8`.
`experiments/utf8/run.sh --search` measures 20 combinations of ASCII group
count (2,3,4,6,8) and vector unrolling (1,2,4,8), then runs the selected default.
Each candidate is checked before timing. This is CPU schedule search, not GPU
synthesis. The default uses three 128-byte ASCII groups and four 32-byte steps.

All three functions return a boolean for the same byte slice. The Form emitter
aligns the ASCII scan after testing the first vector. It uses the three-nibble
lookup method from simdutf's `check_special_cases`, with reordered error bits.
Instead of building previous-byte vectors with cross-lane shuffles, four
overlapping loads provide the current byte and three predecessors. The code
uses two unsigned saturating subtractions for continuation obligations and
reduces errors with bitwise operations. First and last windows use zeroed
System V red-zone storage. The trailing zero detects unfinished sequences.

## Observed performance

Core Ultra X9 388H, logical CPU 3, GCC 16, simdutf haswell. Five fresh processes
after tuning. The same process times all three on identical buffers. Base is
the **same generator** with one 128-byte ASCII group and one dense block per
iteration. Tuned uses three groups and four blocks. Both use the shared
192-byte sparse path. The old prototype (dd0da76, timings in standard.txt)
iterated scalar checks for E0/ED/F0/F4 and is no longer a race competitor.

Medians of five process medians in decimal GB/s. The last column is the
fraction of Base latency saved by Tuned, `1 - Base/Tuned` at fixed size.
It is an observed comparison, **not** the unknown CPU optimality gap.

| 1 MiB fixture | Tuned | simdutf | Base | Base time saved |
|---|---:|---:|---:|---:|
| ASCII | 174.46 | 137.45 | 140.79 | 19.3% |
| Latin | 33.64 | 26.85 | 32.31 | 4.0% |
| CJK | 33.63 | 26.95 | 32.34 | 3.8% |
| Emoji | 33.63 | 27.00 | 32.48 | 3.4% |
| Mixed | 33.78 | 26.97 | 32.40 | 4.1% |
| Sparse | 145.72 | 133.45 | 145.59 | 0.1% |
| Invalid-last | 33.83 | 26.94 | 32.37 | 4.3% |

See [results.txt](results.txt). Each process checks all three against a scalar
decoder on byte pairs at eight offsets, mutations, sparse boundaries and guard
pages (714,721 checks before timing). Each median uses 18 batches of 64 calls,
rotating through all six orders. Sparse has one é per 4096 bytes. Invalid-last
replaces the final byte of Mixed with FF. Warm synthetic fixtures also used in
tuning do not predict streaming, short-message or early-error performance.

The previous kernel stayed in dense mode after a non-ASCII prefix. A screening
run saw 34.89 GB/s on Sparse versus 135.73 for simdutf. After checking the
first block we can resume ASCII scanning when the previous four bytes and
next 28 are ASCII and the error accumulator is zero. Failed sparse groups run
all six vector steps. If the final four bytes may carry obligations, process
the next group without skipping it. The new sparse control flow is tested,
not part of the Lean proof.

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
Pillow, fontconfig, Liberation Mono and ffmpeg. The race reads all lanes from `results.txt`.
Ball periods are 1 MiB divided by median throughput, slowed by 18,000.
