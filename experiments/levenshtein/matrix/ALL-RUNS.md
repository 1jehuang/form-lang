# Levenshtein · all runs

Intel(R) Core(TM) Ultra X9 388H · CPU 3 · 72 words · 2,556 pairs · checksum 554,324

26 main entries + 64 mask trials + 18 retests + 12 batch runs = **120 timed groups**. Times in ms. Lower is better.

## Main leaderboard

| Rank | Implementation | Median ms |
|---:|---|---:|
| 1 | Form Sys AVX2 Myers (Super Optimization) | 0.2783 |
| 2 | Form asm! AVX2 Myers (Super Optimization) | 0.2784 |
| 3 | Form x86! AVX2 Myers (Super Optimization) | 0.2786 |
| 4 | Zig AVX2 Myers | 1.1486 |
| 5 | LLVM IR | 1.2798 |
| 6 | C++ AVX2 Myers | 1.3389 |
| 7 | Rust (edlib) | 2.9212 |
| 8 | Mk SIMD | 10.5365 |
| 9 | ObjC | 31.2788 |
| 10 | Mk scalar | 63.4856 |
| 11 | Swift | 68.0318 |
| 12 | C | 76.0288 |
| 13 | scalar x86-64 | 91.9591 |
| 14 | C++ scalar | 95.2710 |
| 15 | Go | 98.8575 |
| 16 | Zig | 134.1905 |
| 17 | Form Sys | 139.3010 |
| 18 | Form asm! | 140.0070 |
| 19 | Bun compiled | 159.3945 |
| 20 | Bun | 167.0018 |
| 21 | Deno | 177.7970 |
| 22 | Node | 291.1511 |
| 23 | PHP JIT | 1235.9615 |
| 24 | PHP | 2831.1082 |
| 25 | Ruby | 4841.0042 |
| 26 | Python | 7780.0163 |
| — | Blood | no public compiler found |
| — | ASM AVX-512 | AVX-512F unavailable |

All three Form AVX2 rows use byte-identical Myers loops and the same batch planner. Each median covers 33 interleaved calls. The plain Sys and asm! rows are the original scalar dynamic programs.

The three main Form rows use a timed shared C++ driver with repeated-byte counting, a 16-lane wildcard subsequence certificate, skewed clipping and checked adaptive equal-length corridors. Failed certificates fall back to Myers. Historical mask trials use different controls.

The nine equal-length 750-byte words use overlapping triple windows on the main Form paths. Their 36 pairs take nine vector text sweeps per block instead of twelve. The historical mask controls do not use this specialization.

The shared C++ driver builds six overlapping pattern lanes with AVX2 compares and movemasks when the observed byte range is narrow. Alphabet detection and profile construction are timed.

The Form equal-length suffix kernel tightens its right edge after each block using the minimum accumulated excess across all lanes. The original half-width fallback remains available.

Single-block Form kernels can process four unequal-length texts together. Each stream stops at its own endpoint, without padding. The held-out work trace checks that total vector steps are unchanged.

Rust (edlib) uses unmodified rust-edlib 0.7.1 with a maximum-length hint, not a cutoff. This is the fastest independent Rust candidate tested, not the Form-derived Rust port. All 33 measured result lists were checked pairwise against scalar DP.

Zig AVX2 Myers uses a Zig four-lane kernel with the same C++ driver and pairwise checks as LLVM IR. Zig without AVX2 in the label is the separate scalar DP baseline.

Form x86!, C++ AVX2 and LLVM IR use Myers. The scalar and Mk SIMD entries use Wagner-Fischer. These are local implementations, not a reproduction of the chart.

## Form x86! · all 64 mask pairs (Super Optimization search)

Main Form rows and batch runs use asymmetric horizontal encoding. This historical mask sweep reconstructs the old symmetric joint recurrence. (4, 4) here is the prior control, not the new default. See discovery/retest.py for matched comparisons.

Row = first mask, column = second mask. Each cell is a 51-call median with planned batches. (0, 0) is the original mask sequence, (0, 4) changes the second mask and (4, 4) changes both. The fastest sweep result is **not** an independent confirmation.

| First / second | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| 0 | 0.4790 | 0.4333 | 0.4786 | 0.4332 | 0.4666 | 0.4233 | 0.4334 | 0.4335 |
| 1 | 0.4334 | 0.4332 | 0.4331 | 0.4326 | 0.4207 | 0.4204 | 0.4329 | 0.4340 |
| 2 | 0.4323 | 0.4332 | 0.4323 | 0.4328 | 0.4218 | 0.4653 | 0.4328 | 0.4330 |
| 3 | 0.4790 | 0.4080 | 0.4426 | 0.4792 | 0.4214 | 0.4207 | 0.4339 | 0.4329 |
| 4 | 0.4240 | 0.4236 | 0.4695 | 0.4706 | 0.4143 | 0.4144 | 0.4238 | 0.4248 |
| 5 | 0.4676 | 0.4242 | 0.4244 | 0.4252 | 0.4134 | 0.4147 | 0.4250 | 0.4345 |
| 6 | 0.4317 | 0.4337 | 0.4315 | 0.4780 | 0.4199 | 0.4651 | 0.4318 | 0.4781 |
| 7 | 0.4786 | 0.4316 | 0.4319 | 0.4318 | 0.4650 | 0.4652 | 0.4777 | 0.4785 |

## Retests and batch runs

Each listed number is a separate 51-call median, in execution order within its row. Retests alternate the original, symmetric control and sweep winner. If the winner duplicates either, all repeats are retained.

| Form x86! | Median of medians | Every run (ms) |
|---|---:|---|
| (0, 0) | 0.4327 | 0.4332, 0.4328, 0.4325, 0.4330, 0.4324, 0.4325 |
| (4, 4) | 0.4138 | 0.4146, 0.4143, 0.4136, 0.4133, 0.4140, 0.4132 |
| (3, 1) | 0.4329 | 0.4330, 0.4328, 0.4327, 0.4332, 0.4333, 0.4328 |
| fixed | 0.3517 | 0.3520, 0.3503, 0.3516, 0.3517, 0.3511, 0.3610 |
| planned | 0.2075 | 0.2076, 0.2075, 0.2075, 0.2075, 0.2090, 0.2133 |

## Combined ranking · every timed group

Repeats are measurements of the same kernel, not additional languages. Order is the timing group’s position in this session. CPU frequency and load can change between groups.

| Rank | Implementation / trial | Median ms | Calls | Order |
|---:|---|---:|---:|---:|
| 1 | Form x86! planned batches · run 4 (Super Optimization) | 0.207480 | 51 | 33 |
| 2 | Form x86! planned batches · run 3 (Super Optimization) | 0.207498 | 51 | 32 |
| 3 | Form x86! planned batches · run 2 (Super Optimization) | 0.207504 | 51 | 29 |
| 4 | Form x86! planned batches · run 1 (Super Optimization) | 0.207569 | 51 | 28 |
| 5 | Form x86! planned batches · run 5 (Super Optimization) | 0.209044 | 51 | 36 |
| 6 | Form x86! planned batches · run 6 (Super Optimization) | 0.213276 | 51 | 37 |
| 7 | Form Sys AVX2 Myers (Super Optimization) | 0.278335 | 33 | 24 |
| 8 | Form asm! AVX2 Myers (Super Optimization) | 0.278413 | 33 | 25 |
| 9 | Form x86! AVX2 Myers (Super Optimization) | 0.278606 | 33 | 26 |
| 10 | Form x86! fixed batches · run 2 (Super Optimization) | 0.350301 | 51 | 30 |
| 11 | Form x86! fixed batches · run 5 (Super Optimization) | 0.351079 | 51 | 35 |
| 12 | Form x86! fixed batches · run 3 (Super Optimization) | 0.351628 | 51 | 31 |
| 13 | Form x86! fixed batches · run 4 (Super Optimization) | 0.351720 | 51 | 34 |
| 14 | Form x86! fixed batches · run 1 (Super Optimization) | 0.352044 | 51 | 27 |
| 15 | Form x86! fixed batches · run 6 (Super Optimization) | 0.361041 | 51 | 38 |
| 16 | Form x86! (3, 1) · sweep | 0.407971 | 51 | 65 |
| 17 | Form x86! (4, 4) · retest 6 | 0.413151 | 51 | 119 |
| 18 | Form x86! (4, 4) · retest 4 | 0.413335 | 51 | 113 |
| 19 | Form x86! (5, 4) · sweep | 0.413404 | 51 | 64 |
| 20 | Form x86! (4, 4) · retest 3 | 0.413595 | 51 | 110 |
| 21 | Form x86! (4, 4) · retest 5 | 0.414040 | 51 | 116 |
| 22 | Form x86! (4, 4) · retest 2 | 0.414323 | 51 | 107 |
| 23 | Form x86! (4, 4) · sweep | 0.414330 | 51 | 67 |
| 24 | Form x86! (4, 5) · sweep | 0.414366 | 51 | 56 |
| 25 | Form x86! (4, 4) · retest 1 | 0.414572 | 51 | 104 |
| 26 | Form x86! (5, 5) · sweep | 0.414718 | 51 | 82 |
| 27 | Form x86! (6, 4) · sweep | 0.419864 | 51 | 49 |
| 28 | Form x86! (1, 5) · sweep | 0.420384 | 51 | 62 |
| 29 | Form x86! (3, 5) · sweep | 0.420672 | 51 | 58 |
| 30 | Form x86! (1, 4) · sweep | 0.420698 | 51 | 48 |
| 31 | Form x86! (3, 4) · sweep | 0.421440 | 51 | 72 |
| 32 | Form x86! (2, 4) · sweep | 0.421822 | 51 | 73 |
| 33 | Form x86! (0, 5) · sweep | 0.423324 | 51 | 100 |
| 34 | Form x86! (4, 1) · sweep | 0.423608 | 51 | 66 |
| 35 | Form x86! (4, 6) · sweep | 0.423812 | 51 | 47 |
| 36 | Form x86! (4, 0) · sweep | 0.424014 | 51 | 42 |
| 37 | Form x86! (5, 1) · sweep | 0.424218 | 51 | 55 |
| 38 | Form x86! (5, 2) · sweep | 0.424440 | 51 | 60 |
| 39 | Form x86! (4, 7) · sweep | 0.424768 | 51 | 43 |
| 40 | Form x86! (5, 6) · sweep | 0.425045 | 51 | 59 |
| 41 | Form x86! (5, 3) · sweep | 0.425234 | 51 | 68 |
| 42 | Form x86! (6, 2) · sweep | 0.431505 | 51 | 88 |
| 43 | Form x86! (7, 1) · sweep | 0.431583 | 51 | 71 |
| 44 | Form x86! (6, 0) · sweep | 0.431656 | 51 | 53 |
| 45 | Form x86! (6, 6) · sweep | 0.431809 | 51 | 70 |
| 46 | Form x86! (7, 3) · sweep | 0.431827 | 51 | 46 |
| 47 | Form x86! (7, 2) · sweep | 0.431935 | 51 | 51 |
| 48 | Form x86! (2, 2) · sweep | 0.432285 | 51 | 61 |
| 49 | Form x86! (2, 0) · sweep | 0.432290 | 51 | 50 |
| 50 | Form x86! (0, 0) · retest 5 | 0.432432 | 51 | 115 |
| 51 | Form x86! (0, 0) · retest 6 | 0.432508 | 51 | 120 |
| 52 | Form x86! (0, 0) · retest 3 | 0.432544 | 51 | 109 |
| 53 | Form x86! (1, 3) · sweep | 0.432627 | 51 | 44 |
| 54 | Form x86! (3, 1) · retest 3 | 0.432706 | 51 | 111 |
| 55 | Form x86! (2, 3) · sweep | 0.432759 | 51 | 54 |
| 56 | Form x86! (0, 0) · retest 2 | 0.432790 | 51 | 108 |
| 57 | Form x86! (2, 6) · sweep | 0.432798 | 51 | 40 |
| 58 | Form x86! (3, 1) · retest 6 | 0.432832 | 51 | 118 |
| 59 | Form x86! (3, 1) · retest 2 | 0.432848 | 51 | 106 |
| 60 | Form x86! (1, 6) · sweep | 0.432874 | 51 | 45 |
| 61 | Form x86! (3, 7) · sweep | 0.432924 | 51 | 69 |
| 62 | Form x86! (0, 0) · retest 4 | 0.432995 | 51 | 114 |
| 63 | Form x86! (3, 1) · retest 1 | 0.433045 | 51 | 105 |
| 64 | Form x86! (2, 7) · sweep | 0.433046 | 51 | 52 |
| 65 | Form x86! (1, 2) · sweep | 0.433129 | 51 | 86 |
| 66 | Form x86! (1, 1) · sweep | 0.433190 | 51 | 63 |
| 67 | Form x86! (0, 3) · sweep | 0.433195 | 51 | 87 |
| 68 | Form x86! (2, 1) · sweep | 0.433195 | 51 | 101 |
| 69 | Form x86! (0, 0) · retest 1 | 0.433199 | 51 | 103 |
| 70 | Form x86! (3, 1) · retest 4 | 0.433209 | 51 | 112 |
| 71 | Form x86! (0, 1) · sweep | 0.433294 | 51 | 57 |
| 72 | Form x86! (3, 1) · retest 5 | 0.433321 | 51 | 117 |
| 73 | Form x86! (0, 6) · sweep | 0.433367 | 51 | 102 |
| 74 | Form x86! (1, 0) · sweep | 0.433368 | 51 | 85 |
| 75 | Form x86! (0, 7) · sweep | 0.433465 | 51 | 39 |
| 76 | Form x86! (6, 1) · sweep | 0.433655 | 51 | 99 |
| 77 | Form x86! (3, 6) · sweep | 0.433949 | 51 | 41 |
| 78 | Form x86! (1, 7) · sweep | 0.434015 | 51 | 81 |
| 79 | Form x86! (5, 7) · sweep | 0.434505 | 51 | 80 |
| 80 | Form x86! (3, 2) · sweep | 0.442558 | 51 | 98 |
| 81 | Form x86! (7, 4) · sweep | 0.464957 | 51 | 84 |
| 82 | Form x86! (6, 5) · sweep | 0.465123 | 51 | 95 |
| 83 | Form x86! (7, 5) · sweep | 0.465213 | 51 | 77 |
| 84 | Form x86! (2, 5) · sweep | 0.465297 | 51 | 89 |
| 85 | Form x86! (0, 4) · sweep | 0.466614 | 51 | 75 |
| 86 | Form x86! (5, 0) · sweep | 0.467598 | 51 | 74 |
| 87 | Form x86! (4, 2) · sweep | 0.469525 | 51 | 91 |
| 88 | Form x86! (4, 3) · sweep | 0.470553 | 51 | 90 |
| 89 | Form x86! (7, 6) · sweep | 0.477708 | 51 | 97 |
| 90 | Form x86! (6, 3) · sweep | 0.477996 | 51 | 83 |
| 91 | Form x86! (6, 7) · sweep | 0.478077 | 51 | 94 |
| 92 | Form x86! (7, 7) · sweep | 0.478470 | 51 | 96 |
| 93 | Form x86! (0, 2) · sweep | 0.478589 | 51 | 93 |
| 94 | Form x86! (7, 0) · sweep | 0.478597 | 51 | 76 |
| 95 | Form x86! (0, 0) · sweep | 0.478968 | 51 | 79 |
| 96 | Form x86! (3, 0) · sweep | 0.478971 | 51 | 92 |
| 97 | Form x86! (3, 3) · sweep | 0.479169 | 51 | 78 |
| 98 | Zig AVX2 Myers | 1.148570 | 3 | 1 |
| 99 | LLVM IR | 1.279810 | 3 | 2 |
| 100 | C++ AVX2 Myers | 1.338850 | 31 | 23 |
| 101 | Rust (edlib) | 2.921171 | 33 | 18 |
| 102 | Mk SIMD | 10.536472 | 3 | 4 |
| 103 | ObjC | 31.278784 | 3 | 13 |
| 104 | Mk scalar | 63.485577 | 3 | 3 |
| 105 | Swift | 68.031823 | 3 | 6 |
| 106 | C | 76.028831 | 3 | 5 |
| 107 | scalar x86-64 | 91.959100 | 5 | 20 |
| 108 | C++ scalar | 95.271000 | 5 | 19 |
| 109 | Go | 98.857521 | 3 | 12 |
| 110 | Zig | 134.190508 | 3 | 7 |
| 111 | Form Sys | 139.301000 | 5 | 21 |
| 112 | Form asm! | 140.007000 | 5 | 22 |
| 113 | Bun compiled | 159.394550 | 3 | 11 |
| 114 | Bun | 167.001848 | 3 | 10 |
| 115 | Deno | 177.797037 | 3 | 9 |
| 116 | Node | 291.151109 | 3 | 8 |
| 117 | PHP JIT | 1235.961484 | 3 | 15 |
| 118 | PHP | 2831.108227 | 3 | 14 |
| 119 | Ruby | 4841.004238 | 3 | 17 |
| 120 | Python | 7780.016268 | 3 | 16 |

History session: `82623e85f424469f8c385af3e8e1d796`. GPU screening time is excluded because it does not compute edit distances.
