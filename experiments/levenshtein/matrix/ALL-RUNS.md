# Levenshtein · all runs

Intel(R) Core(TM) Ultra X9 388H · CPU 3 · 72 words · 2,556 pairs · checksum 554,324

26 main entries + 64 mask trials + 18 retests + 12 batch runs = **120 timed groups**. Times in ms. Lower is better.

## Main leaderboard

| Rank | Implementation | Median ms |
|---:|---|---:|
| 1 | Form x86! AVX2 Myers (Super Optimization) | 0.4927 |
| 2 | Form asm! AVX2 Myers (Super Optimization) | 0.4932 |
| 3 | Form Sys AVX2 Myers (Super Optimization) | 0.4933 |
| 4 | Zig AVX2 Myers | 1.2176 |
| 5 | LLVM IR | 1.3467 |
| 6 | C++ AVX2 Myers | 1.6502 |
| 7 | Rust (edlib) | 2.5504 |
| 8 | Mk SIMD | 10.6353 |
| 9 | ObjC | 39.7954 |
| 10 | Mk scalar | 60.3052 |
| 11 | Swift | 68.4560 |
| 12 | C | 78.1910 |
| 13 | C++ scalar | 95.1614 |
| 14 | scalar x86-64 | 108.6540 |
| 15 | Go | 109.4193 |
| 16 | Zig | 120.4026 |
| 17 | Bun | 153.5123 |
| 18 | Bun compiled | 155.6246 |
| 19 | Form Sys | 158.2430 |
| 20 | Deno | 167.6325 |
| 21 | Form asm! | 194.1790 |
| 22 | Node | 255.2429 |
| 23 | PHP JIT | 920.8738 |
| 24 | PHP | 2382.7440 |
| 25 | Ruby | 4773.7135 |
| 26 | Python | 7771.6273 |
| — | Blood | no public compiler found |
| — | ASM AVX-512 | AVX-512F unavailable |

All three Form AVX2 rows use byte-identical Myers loops and the same batch planner. Each median covers 33 interleaved calls. The plain Sys and asm! rows are the original scalar dynamic programs.

The three Form AVX2 rows, mask trials and batch controls include a shared C++ repeated-byte shortcut. It resolves 1,521 of 2,556 pairs by counting bytes. The remaining 1,035 pairs use Form Myers. All preprocessing and result assembly are timed.

Rust (edlib) uses unmodified rust-edlib 0.7.1 with a maximum-length hint, not a cutoff. This is the fastest independent Rust candidate tested, not the Form-derived Rust port. All 33 measured result lists were checked pairwise against scalar DP.

Zig AVX2 Myers uses a Zig four-lane kernel with the same C++ driver and pairwise checks as LLVM IR. Zig without AVX2 in the label is the separate scalar DP baseline.

Form x86!, C++ AVX2 and LLVM IR use Myers. The scalar and Mk SIMD entries use Wagner-Fischer. These are local implementations, not a reproduction of the chart.

## Form x86! · all 64 mask pairs (Super Optimization search)

Main Form rows and batch runs use asymmetric horizontal encoding. This historical mask sweep reconstructs the old symmetric joint recurrence. (4, 4) here is the prior control, not the new default. See discovery/retest.py for matched comparisons.

Row = first mask, column = second mask. Each cell is a 51-call median with planned batches. (0, 0) is the original mask sequence, (0, 4) changes the second mask and (4, 4) changes both. The fastest sweep result is **not** an independent confirmation.

| First / second | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| 0 | 0.5246 | 0.5241 | 0.5263 | 0.5254 | 0.5101 | 0.5094 | 0.5249 | 0.4974 |
| 1 | 0.5255 | 0.5247 | 0.5247 | 0.5249 | 0.5104 | 0.5105 | 0.5254 | 0.5265 |
| 2 | 0.5248 | 0.5252 | 0.5268 | 0.5256 | 0.5102 | 0.5107 | 0.5267 | 0.5244 |
| 3 | 0.5250 | 0.5255 | 0.5255 | 0.5242 | 0.5093 | 0.5099 | 0.5253 | 0.5215 |
| 4 | 0.5135 | 0.5149 | 0.5130 | 0.5141 | 0.5011 | 0.5027 | 0.5145 | 0.5138 |
| 5 | 0.5137 | 0.5141 | 0.5147 | 0.5154 | 0.5022 | 0.5024 | 0.5170 | 0.5140 |
| 6 | 0.5240 | 0.5227 | 0.5225 | 0.5242 | 0.5098 | 0.5088 | 0.5245 | 0.5232 |
| 7 | 0.4866 | 0.5200 | 0.5221 | 0.5227 | 0.5093 | 0.5093 | 0.5221 | 0.5246 |

## Retests and batch runs

Each listed number is a separate 51-call median, in execution order within its row. Retests alternate the original, symmetric control and sweep winner. If the winner duplicates either, all repeats are retained.

| Form x86! | Median of medians | Every run (ms) |
|---|---:|---|
| (0, 0) | 0.5243 | 0.5243, 0.5243, 0.5237, 0.5242, 0.5251, 0.5286 |
| (4, 4) | 0.5015 | 0.5015, 0.5017, 0.5014, 0.5010, 0.5011, 0.5025 |
| (7, 0) | 0.5227 | 0.5224, 0.5231, 0.5224, 0.5235, 0.5217, 0.5236 |
| fixed | 0.4638 | 0.4639, 0.4631, 0.4629, 0.4637, 0.4641, 0.4643 |
| planned | 0.3783 | 0.3782, 0.3785, 0.3790, 0.3779, 0.3781, 0.3783 |

## Combined ranking · every timed group

Repeats are measurements of the same kernel, not additional languages. Order is the timing group’s position in this session. CPU frequency and load can change between groups.

| Rank | Implementation / trial | Median ms | Calls | Order |
|---:|---|---:|---:|---:|
| 1 | Form x86! planned batches · run 4 (Super Optimization) | 0.377927 | 51 | 33 |
| 2 | Form x86! planned batches · run 5 (Super Optimization) | 0.378083 | 51 | 36 |
| 3 | Form x86! planned batches · run 1 (Super Optimization) | 0.378213 | 51 | 28 |
| 4 | Form x86! planned batches · run 6 (Super Optimization) | 0.378334 | 51 | 37 |
| 5 | Form x86! planned batches · run 2 (Super Optimization) | 0.378526 | 51 | 29 |
| 6 | Form x86! planned batches · run 3 (Super Optimization) | 0.378971 | 51 | 32 |
| 7 | Form x86! fixed batches · run 3 (Super Optimization) | 0.462908 | 51 | 31 |
| 8 | Form x86! fixed batches · run 2 (Super Optimization) | 0.463117 | 51 | 30 |
| 9 | Form x86! fixed batches · run 4 (Super Optimization) | 0.463730 | 51 | 34 |
| 10 | Form x86! fixed batches · run 1 (Super Optimization) | 0.463883 | 51 | 27 |
| 11 | Form x86! fixed batches · run 5 (Super Optimization) | 0.464066 | 51 | 35 |
| 12 | Form x86! fixed batches · run 6 (Super Optimization) | 0.464302 | 51 | 38 |
| 13 | Form x86! (7, 0) · sweep | 0.486587 | 51 | 76 |
| 14 | Form x86! AVX2 Myers (Super Optimization) | 0.492668 | 33 | 26 |
| 15 | Form asm! AVX2 Myers (Super Optimization) | 0.493160 | 33 | 25 |
| 16 | Form Sys AVX2 Myers (Super Optimization) | 0.493339 | 33 | 24 |
| 17 | Form x86! (0, 7) · sweep | 0.497414 | 51 | 39 |
| 18 | Form x86! (4, 4) · retest 4 | 0.501016 | 51 | 113 |
| 19 | Form x86! (4, 4) · sweep | 0.501111 | 51 | 67 |
| 20 | Form x86! (4, 4) · retest 5 | 0.501146 | 51 | 116 |
| 21 | Form x86! (4, 4) · retest 3 | 0.501387 | 51 | 110 |
| 22 | Form x86! (4, 4) · retest 1 | 0.501546 | 51 | 104 |
| 23 | Form x86! (4, 4) · retest 2 | 0.501712 | 51 | 107 |
| 24 | Form x86! (5, 4) · sweep | 0.502212 | 51 | 64 |
| 25 | Form x86! (5, 5) · sweep | 0.502381 | 51 | 82 |
| 26 | Form x86! (4, 4) · retest 6 | 0.502451 | 51 | 119 |
| 27 | Form x86! (4, 5) · sweep | 0.502696 | 51 | 56 |
| 28 | Form x86! (6, 5) · sweep | 0.508803 | 51 | 95 |
| 29 | Form x86! (3, 4) · sweep | 0.509292 | 51 | 72 |
| 30 | Form x86! (7, 5) · sweep | 0.509310 | 51 | 77 |
| 31 | Form x86! (7, 4) · sweep | 0.509334 | 51 | 84 |
| 32 | Form x86! (0, 5) · sweep | 0.509429 | 51 | 100 |
| 33 | Form x86! (6, 4) · sweep | 0.509809 | 51 | 49 |
| 34 | Form x86! (3, 5) · sweep | 0.509906 | 51 | 58 |
| 35 | Form x86! (0, 4) · sweep | 0.510052 | 51 | 75 |
| 36 | Form x86! (2, 4) · sweep | 0.510190 | 51 | 73 |
| 37 | Form x86! (1, 4) · sweep | 0.510383 | 51 | 48 |
| 38 | Form x86! (1, 5) · sweep | 0.510533 | 51 | 62 |
| 39 | Form x86! (2, 5) · sweep | 0.510690 | 51 | 89 |
| 40 | Form x86! (4, 2) · sweep | 0.513046 | 51 | 91 |
| 41 | Form x86! (4, 0) · sweep | 0.513542 | 51 | 42 |
| 42 | Form x86! (5, 0) · sweep | 0.513705 | 51 | 74 |
| 43 | Form x86! (4, 7) · sweep | 0.513848 | 51 | 43 |
| 44 | Form x86! (5, 7) · sweep | 0.514033 | 51 | 80 |
| 45 | Form x86! (5, 1) · sweep | 0.514058 | 51 | 55 |
| 46 | Form x86! (4, 3) · sweep | 0.514144 | 51 | 90 |
| 47 | Form x86! (4, 6) · sweep | 0.514460 | 51 | 47 |
| 48 | Form x86! (5, 2) · sweep | 0.514747 | 51 | 60 |
| 49 | Form x86! (4, 1) · sweep | 0.514916 | 51 | 66 |
| 50 | Form x86! (5, 3) · sweep | 0.515405 | 51 | 68 |
| 51 | Form x86! (5, 6) · sweep | 0.516951 | 51 | 59 |
| 52 | Form x86! (7, 1) · sweep | 0.520014 | 51 | 71 |
| 53 | Form x86! (3, 7) · sweep | 0.521510 | 51 | 69 |
| 54 | Form x86! (7, 0) · retest 5 | 0.521728 | 51 | 117 |
| 55 | Form x86! (7, 2) · sweep | 0.522100 | 51 | 51 |
| 56 | Form x86! (7, 6) · sweep | 0.522111 | 51 | 97 |
| 57 | Form x86! (7, 0) · retest 3 | 0.522391 | 51 | 111 |
| 58 | Form x86! (7, 0) · retest 1 | 0.522393 | 51 | 105 |
| 59 | Form x86! (6, 2) · sweep | 0.522523 | 51 | 88 |
| 60 | Form x86! (6, 1) · sweep | 0.522666 | 51 | 99 |
| 61 | Form x86! (7, 3) · sweep | 0.522737 | 51 | 46 |
| 62 | Form x86! (7, 0) · retest 2 | 0.523082 | 51 | 106 |
| 63 | Form x86! (6, 7) · sweep | 0.523238 | 51 | 94 |
| 64 | Form x86! (7, 0) · retest 4 | 0.523494 | 51 | 112 |
| 65 | Form x86! (7, 0) · retest 6 | 0.523633 | 51 | 118 |
| 66 | Form x86! (0, 0) · retest 3 | 0.523675 | 51 | 109 |
| 67 | Form x86! (6, 0) · sweep | 0.524031 | 51 | 53 |
| 68 | Form x86! (0, 1) · sweep | 0.524093 | 51 | 57 |
| 69 | Form x86! (3, 3) · sweep | 0.524187 | 51 | 78 |
| 70 | Form x86! (0, 0) · retest 4 | 0.524207 | 51 | 114 |
| 71 | Form x86! (6, 3) · sweep | 0.524213 | 51 | 83 |
| 72 | Form x86! (0, 0) · retest 1 | 0.524291 | 51 | 103 |
| 73 | Form x86! (0, 0) · retest 2 | 0.524337 | 51 | 108 |
| 74 | Form x86! (2, 7) · sweep | 0.524409 | 51 | 52 |
| 75 | Form x86! (6, 6) · sweep | 0.524496 | 51 | 70 |
| 76 | Form x86! (0, 0) · sweep | 0.524560 | 51 | 79 |
| 77 | Form x86! (7, 7) · sweep | 0.524594 | 51 | 96 |
| 78 | Form x86! (1, 1) · sweep | 0.524661 | 51 | 63 |
| 79 | Form x86! (1, 2) · sweep | 0.524679 | 51 | 86 |
| 80 | Form x86! (2, 0) · sweep | 0.524835 | 51 | 50 |
| 81 | Form x86! (1, 3) · sweep | 0.524870 | 51 | 44 |
| 82 | Form x86! (0, 6) · sweep | 0.524922 | 51 | 102 |
| 83 | Form x86! (3, 0) · sweep | 0.524954 | 51 | 92 |
| 84 | Form x86! (0, 0) · retest 5 | 0.525117 | 51 | 115 |
| 85 | Form x86! (2, 1) · sweep | 0.525232 | 51 | 101 |
| 86 | Form x86! (3, 6) · sweep | 0.525350 | 51 | 41 |
| 87 | Form x86! (0, 3) · sweep | 0.525403 | 51 | 87 |
| 88 | Form x86! (1, 6) · sweep | 0.525437 | 51 | 45 |
| 89 | Form x86! (3, 1) · sweep | 0.525453 | 51 | 65 |
| 90 | Form x86! (1, 0) · sweep | 0.525493 | 51 | 85 |
| 91 | Form x86! (3, 2) · sweep | 0.525493 | 51 | 98 |
| 92 | Form x86! (2, 3) · sweep | 0.525640 | 51 | 54 |
| 93 | Form x86! (0, 2) · sweep | 0.526350 | 51 | 93 |
| 94 | Form x86! (1, 7) · sweep | 0.526509 | 51 | 81 |
| 95 | Form x86! (2, 6) · sweep | 0.526688 | 51 | 40 |
| 96 | Form x86! (2, 2) · sweep | 0.526806 | 51 | 61 |
| 97 | Form x86! (0, 0) · retest 6 | 0.528578 | 51 | 120 |
| 98 | Zig AVX2 Myers | 1.217640 | 3 | 1 |
| 99 | LLVM IR | 1.346730 | 3 | 2 |
| 100 | C++ AVX2 Myers | 1.650150 | 31 | 23 |
| 101 | Rust (edlib) | 2.550440 | 33 | 18 |
| 102 | Mk SIMD | 10.635320 | 3 | 4 |
| 103 | ObjC | 39.795388 | 3 | 13 |
| 104 | Mk scalar | 60.305191 | 3 | 3 |
| 105 | Swift | 68.456032 | 3 | 6 |
| 106 | C | 78.191035 | 3 | 5 |
| 107 | C++ scalar | 95.161400 | 5 | 19 |
| 108 | scalar x86-64 | 108.654000 | 5 | 20 |
| 109 | Go | 109.419296 | 3 | 12 |
| 110 | Zig | 120.402638 | 3 | 7 |
| 111 | Bun | 153.512309 | 3 | 10 |
| 112 | Bun compiled | 155.624584 | 3 | 11 |
| 113 | Form Sys | 158.243000 | 5 | 21 |
| 114 | Deno | 167.632502 | 3 | 9 |
| 115 | Form asm! | 194.179000 | 5 | 22 |
| 116 | Node | 255.242912 | 3 | 8 |
| 117 | PHP JIT | 920.873814 | 3 | 15 |
| 118 | PHP | 2382.744013 | 3 | 14 |
| 119 | Ruby | 4773.713531 | 3 | 17 |
| 120 | Python | 7771.627324 | 3 | 16 |

History session: `a6bea7834fa148b29ff01f8047ee8bf1`. GPU screening time is excluded because it does not compute edit distances.
