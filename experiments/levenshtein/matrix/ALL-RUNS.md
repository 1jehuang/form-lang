# Levenshtein · all runs

Intel(R) Core(TM) Ultra X9 388H · CPU 3 · 72 words · 2,556 pairs · checksum 554,324

26 main entries + 64 mask trials + 18 retests + 12 batch runs = **120 timed groups**. Times in ms. Lower is better.

## Main leaderboard

| Rank | Implementation | Median ms |
|---:|---|---:|
| 1 | Form x86! AVX2 Myers (Super Optimization) | 0.4181 |
| 2 | Form asm! AVX2 Myers (Super Optimization) | 0.4183 |
| 3 | Form Sys AVX2 Myers (Super Optimization) | 0.4196 |
| 4 | C++ AVX2 Myers | 1.2165 |
| 5 | Zig AVX2 Myers | 1.4251 |
| 6 | LLVM IR | 1.5691 |
| 7 | Rust (edlib) | 2.2692 |
| 8 | Mk SIMD | 10.6590 |
| 9 | ObjC | 35.5914 |
| 10 | Mk scalar | 63.9643 |
| 11 | Swift | 73.6345 |
| 12 | C | 78.5169 |
| 13 | scalar x86-64 | 80.0624 |
| 14 | C++ scalar | 88.1800 |
| 15 | Go | 108.9926 |
| 16 | Zig | 121.3455 |
| 17 | Form Sys | 133.3270 |
| 18 | Form asm! | 140.3130 |
| 19 | Bun compiled | 146.1305 |
| 20 | Bun | 149.6365 |
| 21 | Deno | 166.7603 |
| 22 | Node | 231.7772 |
| 23 | PHP JIT | 1164.8680 |
| 24 | PHP | 3250.2573 |
| 25 | Ruby | 4714.3891 |
| 26 | Python | 6931.0542 |
| — | Blood | no public compiler found |
| — | ASM AVX-512 | AVX-512F unavailable |

All three Form AVX2 rows use byte-identical Myers loops and the same batch planner. Each median covers 33 interleaved calls. The plain Sys and asm! rows are the original scalar dynamic programs.

The three Form AVX2 rows, mask trials and batch controls include a shared C++ repeated-byte shortcut. It resolves 1,521 of 2,556 pairs by counting bytes. The remaining 1,035 pairs use Form Myers. All preprocessing and result assembly are timed.

Rust (edlib) uses unmodified rust-edlib 0.7.1 with a maximum-length hint, not a cutoff. This is the fastest independent Rust candidate tested, not the Form-derived Rust port. All 33 measured result lists were checked pairwise against scalar DP.

Zig AVX2 Myers uses a Zig four-lane kernel with the same C++ driver and pairwise checks as LLVM IR. Zig without AVX2 in the label is the separate scalar DP baseline.

Form x86!, C++ AVX2 and LLVM IR use Myers. The scalar and Mk SIMD entries use Wagner-Fischer. These are local implementations, not a reproduction of the chart.

## Form x86! · all 64 mask pairs (Super Optimization search)

The two horizontal masks now share a sum. (0, 0) uses the original Boolean chains on that new factorization, not the previous full recurrence. See joint/retest.py for the independent old-versus-new comparison.

Row = first mask, column = second mask. Each cell is a 51-call median with planned batches. (0, 0) is the original mask sequence, (0, 4) changes the second mask and (4, 4) changes both. The fastest sweep result is **not** an independent confirmation.

| First / second | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| 0 | 0.4869 | 0.5224 | 0.4862 | 0.4871 | 0.4740 | 0.4734 | 0.4868 | 0.4878 |
| 1 | 0.4872 | 0.4872 | 0.4865 | 0.4861 | 0.4727 | 0.4724 | 0.4871 | 0.4863 |
| 2 | 0.4867 | 0.4865 | 0.4864 | 0.5038 | 0.4741 | 0.4739 | 0.5001 | 0.4876 |
| 3 | 0.4860 | 0.4878 | 0.4871 | 0.4866 | 0.4732 | 0.4752 | 0.4855 | 0.4881 |
| 4 | 0.4775 | 0.4770 | 0.4768 | 0.4758 | 0.4658 | 0.5016 | 0.4763 | 0.4752 |
| 5 | 0.4768 | 0.5126 | 0.4765 | 0.4762 | 0.4655 | 0.4651 | 0.4768 | 0.4765 |
| 6 | 0.4853 | 0.4841 | 0.4853 | 0.4843 | 0.4718 | 0.4710 | 0.4856 | 0.4838 |
| 7 | 0.4845 | 0.4846 | 0.4857 | 0.4846 | 0.4725 | 0.4711 | 0.4850 | 0.4848 |

## Retests and batch runs

Each listed number is a separate 51-call median, in execution order within its row. Retests alternate the original, current and sweep winner. If the winner duplicates either, all repeats are retained. Batch runs use both optimized masks.

| Form x86! | Median of medians | Every run (ms) |
|---|---:|---|
| (0, 0) | 0.4401 | 0.4867, 0.4409, 0.4401, 0.4400, 0.4402, 0.4395 |
| (4, 4) | 0.4206 | 0.4650, 0.4621, 0.4198, 0.4197, 0.4206, 0.4207 |
| (5, 5) | 0.4203 | 0.4644, 0.4616, 0.4202, 0.4200, 0.4196, 0.4203 |
| fixed | 0.5079 | 0.5073, 0.5080, 0.5078, 0.5082, 0.5080, 0.5078 |
| planned | 0.4196 | 0.4199, 0.4198, 0.4194, 0.4183, 0.4190, 0.4199 |

## Combined ranking · every timed group

Repeats are measurements of the same kernel, not additional languages. Order is the timing group’s position in this session. CPU frequency and load can change between groups.

| Rank | Implementation / trial | Median ms | Calls | Order |
|---:|---|---:|---:|---:|
| 1 | Form x86! AVX2 Myers (Super Optimization) | 0.418146 | 33 | 26 |
| 2 | Form x86! planned batches · run 4 (Super Optimization) | 0.418331 | 51 | 33 |
| 3 | Form asm! AVX2 Myers (Super Optimization) | 0.418349 | 33 | 25 |
| 4 | Form x86! planned batches · run 5 (Super Optimization) | 0.418964 | 51 | 36 |
| 5 | Form x86! planned batches · run 3 (Super Optimization) | 0.419416 | 51 | 32 |
| 6 | Form x86! (5, 5) · retest 5 | 0.419633 | 51 | 117 |
| 7 | Form Sys AVX2 Myers (Super Optimization) | 0.419639 | 33 | 24 |
| 8 | Form x86! (4, 4) · retest 4 | 0.419736 | 51 | 113 |
| 9 | Form x86! (4, 4) · retest 3 | 0.419787 | 51 | 110 |
| 10 | Form x86! planned batches · run 2 (Super Optimization) | 0.419829 | 51 | 29 |
| 11 | Form x86! planned batches · run 1 (Super Optimization) | 0.419882 | 51 | 28 |
| 12 | Form x86! planned batches · run 6 (Super Optimization) | 0.419919 | 51 | 37 |
| 13 | Form x86! (5, 5) · retest 4 | 0.420031 | 51 | 112 |
| 14 | Form x86! (5, 5) · retest 3 | 0.420215 | 51 | 111 |
| 15 | Form x86! (5, 5) · retest 6 | 0.420295 | 51 | 118 |
| 16 | Form x86! (4, 4) · retest 5 | 0.420551 | 51 | 116 |
| 17 | Form x86! (4, 4) · retest 6 | 0.420709 | 51 | 119 |
| 18 | Form x86! (0, 0) · retest 6 | 0.439462 | 51 | 120 |
| 19 | Form x86! (0, 0) · retest 4 | 0.439994 | 51 | 114 |
| 20 | Form x86! (0, 0) · retest 3 | 0.440077 | 51 | 109 |
| 21 | Form x86! (0, 0) · retest 5 | 0.440204 | 51 | 115 |
| 22 | Form x86! (0, 0) · retest 2 | 0.440877 | 51 | 108 |
| 23 | Form x86! (5, 5) · retest 2 | 0.461554 | 51 | 106 |
| 24 | Form x86! (4, 4) · retest 2 | 0.462109 | 51 | 107 |
| 25 | Form x86! (5, 5) · retest 1 | 0.464376 | 51 | 105 |
| 26 | Form x86! (4, 4) · retest 1 | 0.465034 | 51 | 104 |
| 27 | Form x86! (5, 5) · sweep | 0.465091 | 51 | 82 |
| 28 | Form x86! (5, 4) · sweep | 0.465462 | 51 | 64 |
| 29 | Form x86! (4, 4) · sweep | 0.465840 | 51 | 67 |
| 30 | Form x86! (6, 5) · sweep | 0.471029 | 51 | 95 |
| 31 | Form x86! (7, 5) · sweep | 0.471106 | 51 | 77 |
| 32 | Form x86! (6, 4) · sweep | 0.471778 | 51 | 49 |
| 33 | Form x86! (1, 5) · sweep | 0.472404 | 51 | 62 |
| 34 | Form x86! (7, 4) · sweep | 0.472505 | 51 | 84 |
| 35 | Form x86! (1, 4) · sweep | 0.472705 | 51 | 48 |
| 36 | Form x86! (3, 4) · sweep | 0.473240 | 51 | 72 |
| 37 | Form x86! (0, 5) · sweep | 0.473360 | 51 | 100 |
| 38 | Form x86! (2, 5) · sweep | 0.473891 | 51 | 89 |
| 39 | Form x86! (0, 4) · sweep | 0.473965 | 51 | 75 |
| 40 | Form x86! (2, 4) · sweep | 0.474064 | 51 | 73 |
| 41 | Form x86! (4, 7) · sweep | 0.475156 | 51 | 43 |
| 42 | Form x86! (3, 5) · sweep | 0.475239 | 51 | 58 |
| 43 | Form x86! (4, 3) · sweep | 0.475753 | 51 | 90 |
| 44 | Form x86! (5, 3) · sweep | 0.476174 | 51 | 68 |
| 45 | Form x86! (4, 6) · sweep | 0.476318 | 51 | 47 |
| 46 | Form x86! (5, 2) · sweep | 0.476528 | 51 | 60 |
| 47 | Form x86! (5, 7) · sweep | 0.476537 | 51 | 80 |
| 48 | Form x86! (4, 2) · sweep | 0.476770 | 51 | 91 |
| 49 | Form x86! (5, 6) · sweep | 0.476771 | 51 | 59 |
| 50 | Form x86! (5, 0) · sweep | 0.476837 | 51 | 74 |
| 51 | Form x86! (4, 1) · sweep | 0.477020 | 51 | 66 |
| 52 | Form x86! (4, 0) · sweep | 0.477536 | 51 | 42 |
| 53 | Form x86! (6, 7) · sweep | 0.483777 | 51 | 94 |
| 54 | Form x86! (6, 1) · sweep | 0.484110 | 51 | 99 |
| 55 | Form x86! (6, 3) · sweep | 0.484345 | 51 | 83 |
| 56 | Form x86! (7, 0) · sweep | 0.484455 | 51 | 76 |
| 57 | Form x86! (7, 1) · sweep | 0.484640 | 51 | 71 |
| 58 | Form x86! (7, 3) · sweep | 0.484643 | 51 | 46 |
| 59 | Form x86! (7, 7) · sweep | 0.484795 | 51 | 96 |
| 60 | Form x86! (7, 6) · sweep | 0.485034 | 51 | 97 |
| 61 | Form x86! (6, 2) · sweep | 0.485285 | 51 | 88 |
| 62 | Form x86! (6, 0) · sweep | 0.485304 | 51 | 53 |
| 63 | Form x86! (3, 6) · sweep | 0.485527 | 51 | 41 |
| 64 | Form x86! (6, 6) · sweep | 0.485568 | 51 | 70 |
| 65 | Form x86! (7, 2) · sweep | 0.485720 | 51 | 51 |
| 66 | Form x86! (3, 0) · sweep | 0.486013 | 51 | 92 |
| 67 | Form x86! (1, 3) · sweep | 0.486076 | 51 | 44 |
| 68 | Form x86! (0, 2) · sweep | 0.486194 | 51 | 93 |
| 69 | Form x86! (1, 7) · sweep | 0.486341 | 51 | 81 |
| 70 | Form x86! (2, 2) · sweep | 0.486350 | 51 | 61 |
| 71 | Form x86! (1, 2) · sweep | 0.486513 | 51 | 86 |
| 72 | Form x86! (2, 1) · sweep | 0.486532 | 51 | 101 |
| 73 | Form x86! (3, 3) · sweep | 0.486599 | 51 | 78 |
| 74 | Form x86! (2, 0) · sweep | 0.486669 | 51 | 50 |
| 75 | Form x86! (0, 0) · retest 1 | 0.486683 | 51 | 103 |
| 76 | Form x86! (0, 6) · sweep | 0.486825 | 51 | 102 |
| 77 | Form x86! (0, 0) · sweep | 0.486925 | 51 | 79 |
| 78 | Form x86! (0, 3) · sweep | 0.487061 | 51 | 87 |
| 79 | Form x86! (3, 2) · sweep | 0.487077 | 51 | 98 |
| 80 | Form x86! (1, 6) · sweep | 0.487126 | 51 | 45 |
| 81 | Form x86! (1, 1) · sweep | 0.487216 | 51 | 63 |
| 82 | Form x86! (1, 0) · sweep | 0.487249 | 51 | 85 |
| 83 | Form x86! (2, 7) · sweep | 0.487592 | 51 | 52 |
| 84 | Form x86! (3, 1) · sweep | 0.487785 | 51 | 65 |
| 85 | Form x86! (0, 7) · sweep | 0.487819 | 51 | 39 |
| 86 | Form x86! (3, 7) · sweep | 0.488073 | 51 | 69 |
| 87 | Form x86! (2, 6) · sweep | 0.500051 | 51 | 40 |
| 88 | Form x86! (4, 5) · sweep | 0.501581 | 51 | 56 |
| 89 | Form x86! (2, 3) · sweep | 0.503849 | 51 | 54 |
| 90 | Form x86! fixed batches · run 1 (Super Optimization) | 0.507270 | 51 | 27 |
| 91 | Form x86! fixed batches · run 3 (Super Optimization) | 0.507790 | 51 | 31 |
| 92 | Form x86! fixed batches · run 6 (Super Optimization) | 0.507791 | 51 | 38 |
| 93 | Form x86! fixed batches · run 5 (Super Optimization) | 0.507971 | 51 | 35 |
| 94 | Form x86! fixed batches · run 2 (Super Optimization) | 0.507979 | 51 | 30 |
| 95 | Form x86! fixed batches · run 4 (Super Optimization) | 0.508181 | 51 | 34 |
| 96 | Form x86! (5, 1) · sweep | 0.512565 | 51 | 55 |
| 97 | Form x86! (0, 1) · sweep | 0.522440 | 51 | 57 |
| 98 | C++ AVX2 Myers | 1.216500 | 31 | 23 |
| 99 | Zig AVX2 Myers | 1.425110 | 3 | 1 |
| 100 | LLVM IR | 1.569090 | 3 | 2 |
| 101 | Rust (edlib) | 2.269239 | 33 | 18 |
| 102 | Mk SIMD | 10.658951 | 3 | 4 |
| 103 | ObjC | 35.591397 | 3 | 13 |
| 104 | Mk scalar | 63.964334 | 3 | 3 |
| 105 | Swift | 73.634451 | 3 | 6 |
| 106 | C | 78.516948 | 3 | 5 |
| 107 | scalar x86-64 | 80.062400 | 5 | 20 |
| 108 | C++ scalar | 88.180000 | 5 | 19 |
| 109 | Go | 108.992581 | 3 | 12 |
| 110 | Zig | 121.345481 | 3 | 7 |
| 111 | Form Sys | 133.327000 | 5 | 21 |
| 112 | Form asm! | 140.313000 | 5 | 22 |
| 113 | Bun compiled | 146.130479 | 3 | 11 |
| 114 | Bun | 149.636474 | 3 | 10 |
| 115 | Deno | 166.760303 | 3 | 9 |
| 116 | Node | 231.777220 | 3 | 8 |
| 117 | PHP JIT | 1164.867999 | 3 | 15 |
| 118 | PHP | 3250.257335 | 3 | 14 |
| 119 | Ruby | 4714.389130 | 3 | 17 |
| 120 | Python | 6931.054249 | 3 | 16 |

History session: `f737868c5bc3437b88fbf019b91ad0df`. GPU screening time is excluded because it does not compute edit distances.
