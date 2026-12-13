# Levenshtein · all runs

Intel(R) Core(TM) Ultra X9 388H · CPU 3 · 72 words · 2,556 pairs · checksum 554,324

26 main entries + 64 mask trials + 18 retests + 12 batch runs = **120 timed groups**. Times in ms. Lower is better.

## Main leaderboard

| Rank | Implementation | Median ms |
|---:|---|---:|
| 1 | Form x86! AVX2 Myers (Super Optimization) | 0.1933 |
| 2 | Form asm! AVX2 Myers (Super Optimization) | 0.1933 |
| 3 | Form Sys AVX2 Myers (Super Optimization) | 0.1935 |
| 4 | C++ AVX2 Myers | 0.9420 |
| 5 | Zig AVX2 Myers | 1.2450 |
| 6 | LLVM IR | 1.3702 |
| 7 | Rust (edlib) | 1.8314 |
| 8 | Mk SIMD | 9.3502 |
| 9 | ObjC | 28.4484 |
| 10 | Mk scalar | 56.4949 |
| 11 | scalar x86-64 | 59.4006 |
| 12 | C++ scalar | 59.4447 |
| 13 | Swift | 59.5288 |
| 14 | C | 68.5569 |
| 15 | Go | 85.8983 |
| 16 | Form Sys | 96.8677 |
| 17 | Form asm! | 99.5543 |
| 18 | Zig | 100.4560 |
| 19 | Bun compiled | 134.3962 |
| 20 | Bun | 135.9725 |
| 21 | Deno | 140.5061 |
| 22 | Node | 207.1159 |
| 23 | PHP JIT | 909.1570 |
| 24 | PHP | 2089.0871 |
| 25 | Ruby | 3698.2063 |
| 26 | Python | 5500.2319 |
| — | Blood | no public compiler found |
| — | ASM AVX-512 | AVX-512F unavailable |

All three Form AVX2 rows use byte-identical Myers loops and the same batch planner. Each median covers 33 interleaved calls. The plain Sys and asm! rows are the original scalar dynamic programs.

The three main Form rows use a timed shared C++ driver with repeated-byte counting, a 16-lane wildcard subsequence certificate, skewed clipping and checked adaptive equal-length corridors. Failed certificates fall back to Myers. Historical mask trials use different controls.

The nine equal-length 750-byte words use overlapping triple windows on the main Form paths. Their 36 pairs take nine vector text sweeps per block instead of twelve. The historical mask controls do not use this specialization.

The shared C++ driver builds six overlapping pattern lanes with AVX2 compares and movemasks when the observed byte range is narrow. Alphabet detection and profile construction are timed.

The Form equal-length suffix kernel tightens its right edge after each block using the minimum accumulated excess across all lanes. The original half-width fallback remains available.

Single-block Form kernels can process four unequal-length texts together. Each stream stops at its own endpoint, without padding. The held-out work trace checks that total vector steps are unchanged.

The shared Form driver also scans discarded carries to tighten the left edge of three-stream suffix batches. All four scan iterations are inside the timer.

Rust (edlib) uses unmodified rust-edlib 0.7.1 with a maximum-length hint, not a cutoff. This is the fastest independent Rust candidate tested, not the Form-derived Rust port. All 33 measured result lists were checked pairwise against scalar DP.

Zig AVX2 Myers uses a Zig four-lane kernel with the same C++ driver and pairwise checks as LLVM IR. Zig without AVX2 in the label is the separate scalar DP baseline.

Form x86!, C++ AVX2 and LLVM IR use Myers. The scalar and Mk SIMD entries use Wagner-Fischer. These are local implementations, not a reproduction of the chart.

## Form x86! · all 64 mask pairs (Super Optimization search)

Main Form rows and batch runs use asymmetric horizontal encoding. This historical mask sweep reconstructs the old symmetric joint recurrence. (4, 4) here is the prior control, not the new default. See discovery/retest.py for matched comparisons.

Row = first mask, column = second mask. Each cell is a 51-call median with planned batches. (0, 0) is the original mask sequence, (0, 4) changes the second mask and (4, 4) changes both. The fastest sweep result is **not** an independent confirmation.

| First / second | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| 0 | 0.4799 | 0.5164 | 0.4796 | 0.4797 | 0.4665 | 0.4661 | 0.4801 | 0.5248 |
| 1 | 0.4790 | 0.4806 | 0.4796 | 0.5167 | 0.5045 | 0.4666 | 0.5164 | 0.4793 |
| 2 | 0.5160 | 0.4795 | 0.4794 | 0.5164 | 0.4667 | 0.4664 | 0.5614 | 0.5163 |
| 3 | 0.4791 | 0.5161 | 0.4792 | 0.4798 | 0.4671 | 0.4667 | 0.5292 | 0.4797 |
| 4 | 0.5071 | 0.4909 | 0.4253 | 0.4693 | 0.4586 | 0.4958 | 0.5078 | 0.5067 |
| 5 | 0.4703 | 0.5072 | 0.4707 | 0.4708 | 0.4956 | 0.4581 | 0.4702 | 0.4701 |
| 6 | 0.5148 | 0.4793 | 0.4783 | 0.4786 | 0.5018 | 0.4651 | 0.5147 | 0.4792 |
| 7 | 0.4786 | 0.4793 | 0.5156 | 0.5157 | 0.4654 | 0.4653 | 0.4779 | 0.4777 |

## Retests and batch runs

Each listed number is a separate 51-call median, in execution order within its row. Retests alternate the original, symmetric control and sweep winner. If the winner duplicates either, all repeats are retained.

| Form x86! | Median of medians | Every run (ms) |
|---|---:|---|
| (0, 0) | 0.4800 | 0.4798, 0.4794, 0.4783, 0.4802, 0.4801, 0.5167 |
| (4, 4) | 0.4583 | 0.4598, 0.4472, 0.4283, 0.4588, 0.4578, 0.4964 |
| (4, 2) | 0.4700 | 0.4698, 0.4244, 0.4696, 0.4703, 0.4764, 0.5083 |
| fixed | 0.3425 | 0.3343, 0.3362, 0.3427, 0.3430, 0.3422, 0.3444 |
| planned | 0.1977 | 0.1928, 0.1928, 0.1978, 0.1977, 0.1978, 0.1978 |

## Combined ranking · every timed group

Repeats are measurements of the same kernel, not additional languages. Order is the timing group’s position in this session. CPU frequency and load can change between groups.

| Rank | Implementation / trial | Median ms | Calls | Order |
|---:|---|---:|---:|---:|
| 1 | Form x86! planned batches · run 2 (Super Optimization) | 0.192821 | 51 | 29 |
| 2 | Form x86! planned batches · run 1 (Super Optimization) | 0.192833 | 51 | 28 |
| 3 | Form x86! AVX2 Myers (Super Optimization) | 0.193305 | 33 | 26 |
| 4 | Form asm! AVX2 Myers (Super Optimization) | 0.193309 | 33 | 25 |
| 5 | Form Sys AVX2 Myers (Super Optimization) | 0.193529 | 33 | 24 |
| 6 | Form x86! planned batches · run 4 (Super Optimization) | 0.197714 | 51 | 33 |
| 7 | Form x86! planned batches · run 3 (Super Optimization) | 0.197758 | 51 | 32 |
| 8 | Form x86! planned batches · run 6 (Super Optimization) | 0.197768 | 51 | 37 |
| 9 | Form x86! planned batches · run 5 (Super Optimization) | 0.197791 | 51 | 36 |
| 10 | Form x86! fixed batches · run 1 (Super Optimization) | 0.334253 | 51 | 27 |
| 11 | Form x86! fixed batches · run 2 (Super Optimization) | 0.336152 | 51 | 30 |
| 12 | Form x86! fixed batches · run 5 (Super Optimization) | 0.342247 | 51 | 35 |
| 13 | Form x86! fixed batches · run 3 (Super Optimization) | 0.342715 | 51 | 31 |
| 14 | Form x86! fixed batches · run 4 (Super Optimization) | 0.342971 | 51 | 34 |
| 15 | Form x86! fixed batches · run 6 (Super Optimization) | 0.344388 | 51 | 38 |
| 16 | Form x86! (4, 2) · retest 2 | 0.424386 | 51 | 106 |
| 17 | Form x86! (4, 2) · sweep | 0.425256 | 51 | 91 |
| 18 | Form x86! (4, 4) · retest 3 | 0.428292 | 51 | 110 |
| 19 | Form x86! (4, 4) · retest 2 | 0.447242 | 51 | 107 |
| 20 | Form x86! (4, 4) · retest 5 | 0.457779 | 51 | 116 |
| 21 | Form x86! (5, 5) · sweep | 0.458102 | 51 | 82 |
| 22 | Form x86! (4, 4) · sweep | 0.458637 | 51 | 67 |
| 23 | Form x86! (4, 4) · retest 4 | 0.458783 | 51 | 113 |
| 24 | Form x86! (4, 4) · retest 1 | 0.459756 | 51 | 104 |
| 25 | Form x86! (6, 5) · sweep | 0.465051 | 51 | 95 |
| 26 | Form x86! (7, 5) · sweep | 0.465260 | 51 | 77 |
| 27 | Form x86! (7, 4) · sweep | 0.465419 | 51 | 84 |
| 28 | Form x86! (0, 5) · sweep | 0.466056 | 51 | 100 |
| 29 | Form x86! (2, 5) · sweep | 0.466364 | 51 | 89 |
| 30 | Form x86! (0, 4) · sweep | 0.466473 | 51 | 75 |
| 31 | Form x86! (1, 5) · sweep | 0.466561 | 51 | 62 |
| 32 | Form x86! (3, 5) · sweep | 0.466682 | 51 | 58 |
| 33 | Form x86! (2, 4) · sweep | 0.466717 | 51 | 73 |
| 34 | Form x86! (3, 4) · sweep | 0.467124 | 51 | 72 |
| 35 | Form x86! (4, 3) · sweep | 0.469306 | 51 | 90 |
| 36 | Form x86! (4, 2) · retest 3 | 0.469641 | 51 | 111 |
| 37 | Form x86! (4, 2) · retest 1 | 0.469764 | 51 | 105 |
| 38 | Form x86! (5, 7) · sweep | 0.470061 | 51 | 80 |
| 39 | Form x86! (5, 6) · sweep | 0.470207 | 51 | 59 |
| 40 | Form x86! (4, 2) · retest 4 | 0.470261 | 51 | 112 |
| 41 | Form x86! (5, 0) · sweep | 0.470307 | 51 | 74 |
| 42 | Form x86! (5, 2) · sweep | 0.470703 | 51 | 60 |
| 43 | Form x86! (5, 3) · sweep | 0.470798 | 51 | 68 |
| 44 | Form x86! (4, 2) · retest 5 | 0.476414 | 51 | 117 |
| 45 | Form x86! (7, 7) · sweep | 0.477680 | 51 | 96 |
| 46 | Form x86! (7, 6) · sweep | 0.477920 | 51 | 97 |
| 47 | Form x86! (0, 0) · retest 3 | 0.478262 | 51 | 109 |
| 48 | Form x86! (6, 2) · sweep | 0.478348 | 51 | 88 |
| 49 | Form x86! (6, 3) · sweep | 0.478561 | 51 | 83 |
| 50 | Form x86! (7, 0) · sweep | 0.478596 | 51 | 76 |
| 51 | Form x86! (1, 0) · sweep | 0.478993 | 51 | 85 |
| 52 | Form x86! (3, 0) · sweep | 0.479124 | 51 | 92 |
| 53 | Form x86! (3, 2) · sweep | 0.479197 | 51 | 98 |
| 54 | Form x86! (6, 7) · sweep | 0.479222 | 51 | 94 |
| 55 | Form x86! (6, 1) · sweep | 0.479252 | 51 | 99 |
| 56 | Form x86! (7, 1) · sweep | 0.479258 | 51 | 71 |
| 57 | Form x86! (1, 7) · sweep | 0.479318 | 51 | 81 |
| 58 | Form x86! (0, 0) · retest 2 | 0.479383 | 51 | 108 |
| 59 | Form x86! (2, 2) · sweep | 0.479426 | 51 | 61 |
| 60 | Form x86! (2, 1) · sweep | 0.479504 | 51 | 101 |
| 61 | Form x86! (1, 2) · sweep | 0.479589 | 51 | 86 |
| 62 | Form x86! (0, 2) · sweep | 0.479627 | 51 | 93 |
| 63 | Form x86! (3, 7) · sweep | 0.479650 | 51 | 69 |
| 64 | Form x86! (0, 3) · sweep | 0.479656 | 51 | 87 |
| 65 | Form x86! (3, 3) · sweep | 0.479780 | 51 | 78 |
| 66 | Form x86! (0, 0) · retest 1 | 0.479808 | 51 | 103 |
| 67 | Form x86! (0, 0) · sweep | 0.479865 | 51 | 79 |
| 68 | Form x86! (0, 6) · sweep | 0.480089 | 51 | 102 |
| 69 | Form x86! (0, 0) · retest 5 | 0.480107 | 51 | 115 |
| 70 | Form x86! (0, 0) · retest 4 | 0.480239 | 51 | 114 |
| 71 | Form x86! (1, 1) · sweep | 0.480591 | 51 | 63 |
| 72 | Form x86! (4, 1) · sweep | 0.490907 | 51 | 66 |
| 73 | Form x86! (5, 4) · sweep | 0.495565 | 51 | 64 |
| 74 | Form x86! (4, 5) · sweep | 0.495848 | 51 | 56 |
| 75 | Form x86! (4, 4) · retest 6 | 0.496385 | 51 | 119 |
| 76 | Form x86! (6, 4) · sweep | 0.501759 | 51 | 49 |
| 77 | Form x86! (1, 4) · sweep | 0.504455 | 51 | 48 |
| 78 | Form x86! (4, 7) · sweep | 0.506675 | 51 | 43 |
| 79 | Form x86! (4, 0) · sweep | 0.507062 | 51 | 42 |
| 80 | Form x86! (5, 1) · sweep | 0.507193 | 51 | 55 |
| 81 | Form x86! (4, 6) · sweep | 0.507753 | 51 | 47 |
| 82 | Form x86! (4, 2) · retest 6 | 0.508348 | 51 | 118 |
| 83 | Form x86! (6, 6) · sweep | 0.514653 | 51 | 70 |
| 84 | Form x86! (6, 0) · sweep | 0.514830 | 51 | 53 |
| 85 | Form x86! (7, 2) · sweep | 0.515553 | 51 | 51 |
| 86 | Form x86! (7, 3) · sweep | 0.515672 | 51 | 46 |
| 87 | Form x86! (2, 0) · sweep | 0.516004 | 51 | 50 |
| 88 | Form x86! (3, 1) · sweep | 0.516118 | 51 | 65 |
| 89 | Form x86! (2, 7) · sweep | 0.516256 | 51 | 52 |
| 90 | Form x86! (2, 3) · sweep | 0.516370 | 51 | 54 |
| 91 | Form x86! (0, 1) · sweep | 0.516423 | 51 | 57 |
| 92 | Form x86! (1, 6) · sweep | 0.516437 | 51 | 45 |
| 93 | Form x86! (1, 3) · sweep | 0.516688 | 51 | 44 |
| 94 | Form x86! (0, 0) · retest 6 | 0.516715 | 51 | 120 |
| 95 | Form x86! (0, 7) · sweep | 0.524768 | 51 | 39 |
| 96 | Form x86! (3, 6) · sweep | 0.529248 | 51 | 41 |
| 97 | Form x86! (2, 6) · sweep | 0.561420 | 51 | 40 |
| 98 | C++ AVX2 Myers | 0.941988 | 31 | 23 |
| 99 | Zig AVX2 Myers | 1.245010 | 3 | 1 |
| 100 | LLVM IR | 1.370170 | 3 | 2 |
| 101 | Rust (edlib) | 1.831434 | 33 | 18 |
| 102 | Mk SIMD | 9.350153 | 3 | 4 |
| 103 | ObjC | 28.448393 | 3 | 13 |
| 104 | Mk scalar | 56.494876 | 3 | 3 |
| 105 | scalar x86-64 | 59.400600 | 5 | 20 |
| 106 | C++ scalar | 59.444700 | 5 | 19 |
| 107 | Swift | 59.528760 | 3 | 6 |
| 108 | C | 68.556874 | 3 | 5 |
| 109 | Go | 85.898283 | 3 | 12 |
| 110 | Form Sys | 96.867700 | 5 | 21 |
| 111 | Form asm! | 99.554300 | 5 | 22 |
| 112 | Zig | 100.455974 | 3 | 7 |
| 113 | Bun compiled | 134.396205 | 3 | 11 |
| 114 | Bun | 135.972487 | 3 | 10 |
| 115 | Deno | 140.506127 | 3 | 9 |
| 116 | Node | 207.115900 | 3 | 8 |
| 117 | PHP JIT | 909.156960 | 3 | 15 |
| 118 | PHP | 2089.087144 | 3 | 14 |
| 119 | Ruby | 3698.206267 | 3 | 17 |
| 120 | Python | 5500.231935 | 3 | 16 |

History session: `14e9ec22f10c437989f3783a5e456ae1`. GPU screening time is excluded because it does not compute edit distances.
