# UTF-8 validation: Form x86! vs simdutf

Run `CPU=3 experiments/utf8/run.sh` on x86-64 Linux with AVX2, Lake,
GCC (C++20), curl and taskset. Pick an allowed logical CPU. First run downloads
SHA-256 pinned simdutf v9.5.1 amalgamated sources into `.lake/utf8`.

Both functions return a boolean for the same byte slice. The experimental
Form generator emits a 128-byte ASCII scan and 32-byte AVX2 validator.
Lead-byte masks shifted by 1, 2 and 3 specify required continuation positions.
The high bits seed the next block. E0, ED, F0 and F4 need additional second-byte
checks. C++ handles the final 0–31 bytes. This is a hand-written kernel,
not a synthesized or formally verified implementation.

Before timing, compare both against an independent scalar decoder on all
65,536 byte pairs at eight offsets with fixed surrounding bytes, plus seeded
truncations and mutations. Each timed fixture is also checked. Report median
decimal GB/s over 16 batches of 64 calls in alternating order on repeated
1 MiB synthetic buffers. Invalid-last changes the final byte to FF. These are
warm-buffer measurements, not streaming throughput or a cycle guarantee.
Ratios above 1 favor Form. This is a different workload from edit distance.

## Sample run: Core Ultra X9 388H, CPU 3

```text
Build completed successfully (17 jobs).
624113 checks passed. simdutf backend: haswell
GB/s               Form  simdutf    ratio
ASCII            102.55   143.24    0.72x
Latin             18.02    21.22    0.85x
CJK               17.91    21.57    0.83x
Emoji              5.29    27.15    0.19x
Mixed              8.44    26.97    0.31x
Invalid-last       8.42    27.11    0.31x
```
