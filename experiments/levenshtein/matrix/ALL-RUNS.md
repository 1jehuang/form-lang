# Levenshtein · all runs

Intel(R) Core(TM) Ultra X9 388H · CPU 3 · 72 words · 2,556 pairs · checksum 554,324

26 main entries + 64 mask trials + 18 retests + 12 batch runs = **120 timed groups**. Times in ms. Lower is better.

## Main leaderboard

| Rank | Implementation | Median ms |
|---:|---|---:|
| 1 | Form Sys AVX2 Myers (Super Optimization) | 0.2638 |
| 2 | Form x86! AVX2 Myers (Super Optimization) | 0.2648 |
| 3 | Form asm! AVX2 Myers (Super Optimization) | 0.2654 |
| 4 | C++ AVX2 Myers | 1.2103 |
| 5 | Zig AVX2 Myers | 1.9432 |
| 6 | LLVM IR | 2.1877 |
| 7 | Rust (edlib) | 2.7116 |
| 8 | Mk SIMD | 17.8744 |
| 9 | ObjC | 44.5780 |
| 10 | C++ scalar | 94.2706 |
| 11 | scalar x86-64 | 105.0150 |
| 12 | Mk scalar | 107.6653 |
| 13 | Swift | 111.9461 |
| 14 | Form asm! | 125.5790 |
| 15 | C | 127.7490 |
| 16 | Go | 146.3919 |
| 17 | Form Sys | 150.0760 |
| 18 | Zig | 154.6276 |
| 19 | Bun | 198.8618 |
| 20 | Deno | 204.5551 |
| 21 | Bun compiled | 205.6773 |
| 22 | Node | 325.5546 |
| 23 | PHP JIT | 1502.1625 |
| 24 | PHP | 3498.2665 |
| 25 | Ruby | 6666.4062 |
| 26 | Python | 11525.2858 |
| — | Blood | no public compiler found |
| — | ASM AVX-512 | AVX-512F unavailable |

All three Form AVX2 rows use byte-identical Myers loops and the same batch planner. Each median covers 33 interleaved calls. The plain Sys and asm! rows are the original scalar dynamic programs.

The three main Form rows use a timed shared C++ driver with repeated-byte counting, a 16-lane wildcard subsequence certificate, skewed clipping and checked adaptive equal-length corridors. Failed certificates fall back to Myers. Historical mask trials use different controls.

The nine equal-length 750-byte words use overlapping triple windows on the main Form paths. Their 36 pairs take nine vector text sweeps per block instead of twelve. The historical mask controls do not use this specialization.

The shared C++ driver builds six overlapping pattern lanes with AVX2 compares and movemasks when the observed byte range is narrow. Alphabet detection and profile construction are timed.

Rust (edlib) uses unmodified rust-edlib 0.7.1 with a maximum-length hint, not a cutoff. This is the fastest independent Rust candidate tested, not the Form-derived Rust port. All 33 measured result lists were checked pairwise against scalar DP.

Zig AVX2 Myers uses a Zig four-lane kernel with the same C++ driver and pairwise checks as LLVM IR. Zig without AVX2 in the label is the separate scalar DP baseline.

Form x86!, C++ AVX2 and LLVM IR use Myers. The scalar and Mk SIMD entries use Wagner-Fischer. These are local implementations, not a reproduction of the chart.

## Form x86! · all 64 mask pairs (Super Optimization search)

Main Form rows and batch runs use asymmetric horizontal encoding. This historical mask sweep reconstructs the old symmetric joint recurrence. (4, 4) here is the prior control, not the new default. See discovery/retest.py for matched comparisons.

Row = first mask, column = second mask. Each cell is a 51-call median with planned batches. (0, 0) is the original mask sequence, (0, 4) changes the second mask and (4, 4) changes both. The fastest sweep result is **not** an independent confirmation.

| First / second | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| 0 | 0.7562 | 0.7079 | 0.7492 | 0.7475 | 0.7268 | 0.6905 | 0.7072 | 0.7077 |
| 1 | 0.7537 | 0.7531 | 0.7521 | 0.7103 | 0.7275 | 0.7319 | 0.7069 | 0.7466 |
| 2 | 0.7466 | 0.7084 | 0.7466 | 0.7091 | 0.7307 | 0.7300 | 0.7083 | 0.7508 |
| 3 | 0.7448 | 0.7449 | 0.7191 | 0.7544 | 0.7296 | 0.6905 | 0.7090 | 0.7453 |
| 4 | 0.6972 | 0.6990 | 0.6965 | 0.6981 | 0.6858 | 0.6896 | 0.7541 | 0.6977 |
| 5 | 0.7348 | 0.7356 | 0.6973 | 0.6991 | 0.7133 | 0.7195 | 0.6942 | 0.7400 |
| 6 | 0.7450 | 0.7069 | 0.7455 | 0.7508 | 0.7270 | 0.6918 | 0.7469 | 0.7076 |
| 7 | 0.7451 | 0.7488 | 0.7448 | 0.7108 | 0.7325 | 0.7277 | 0.7252 | 0.7062 |

## Retests and batch runs

Each listed number is a separate 51-call median, in execution order within its row. Retests alternate the original, symmetric control and sweep winner. If the winner duplicates either, all repeats are retained.

| Form x86! | Median of medians | Every run (ms) |
|---|---:|---|
| (0, 0) | 0.7091 | 0.7095, 0.7096, 0.7092, 0.7080, 0.7070, 0.7091 |
| (4, 4) | 0.6809 | 0.6791, 0.6801, 0.6824, 0.6790, 0.6858, 0.7150, 0.6801, 0.6817, 0.6793, 0.6793, 0.6860, 0.6898 |
| fixed | 0.4037 | 0.4040, 0.4035, 0.4028, 0.4033, 0.4039, 0.4040 |
| planned | 0.2476 | 0.2477, 0.2475, 0.2474, 0.2478, 0.2486, 0.2474 |

## Combined ranking · every timed group

Repeats are measurements of the same kernel, not additional languages. Order is the timing group’s position in this session. CPU frequency and load can change between groups.

| Rank | Implementation / trial | Median ms | Calls | Order |
|---:|---|---:|---:|---:|
| 1 | Form x86! planned batches · run 6 (Super Optimization) | 0.247428 | 51 | 37 |
| 2 | Form x86! planned batches · run 3 (Super Optimization) | 0.247440 | 51 | 32 |
| 3 | Form x86! planned batches · run 2 (Super Optimization) | 0.247452 | 51 | 29 |
| 4 | Form x86! planned batches · run 1 (Super Optimization) | 0.247694 | 51 | 28 |
| 5 | Form x86! planned batches · run 4 (Super Optimization) | 0.247798 | 51 | 33 |
| 6 | Form x86! planned batches · run 5 (Super Optimization) | 0.248616 | 51 | 36 |
| 7 | Form Sys AVX2 Myers (Super Optimization) | 0.263844 | 33 | 24 |
| 8 | Form x86! AVX2 Myers (Super Optimization) | 0.264811 | 33 | 26 |
| 9 | Form asm! AVX2 Myers (Super Optimization) | 0.265383 | 33 | 25 |
| 10 | Form x86! fixed batches · run 3 (Super Optimization) | 0.402768 | 51 | 31 |
| 11 | Form x86! fixed batches · run 4 (Super Optimization) | 0.403331 | 51 | 34 |
| 12 | Form x86! fixed batches · run 2 (Super Optimization) | 0.403467 | 51 | 30 |
| 13 | Form x86! fixed batches · run 5 (Super Optimization) | 0.403939 | 51 | 35 |
| 14 | Form x86! fixed batches · run 1 (Super Optimization) | 0.403993 | 51 | 27 |
| 15 | Form x86! fixed batches · run 6 (Super Optimization) | 0.404026 | 51 | 38 |
| 16 | Form x86! (4, 4) · retest 4 | 0.678955 | 51 | 107 |
| 17 | Form x86! (4, 4) · retest 1 | 0.679122 | 51 | 104 |
| 18 | Form x86! (4, 4) · retest 9 | 0.679296 | 51 | 116 |
| 19 | Form x86! (4, 4) · retest 10 | 0.679305 | 51 | 117 |
| 20 | Form x86! (4, 4) · retest 2 | 0.680060 | 51 | 105 |
| 21 | Form x86! (4, 4) · retest 7 | 0.680122 | 51 | 112 |
| 22 | Form x86! (4, 4) · retest 8 | 0.681731 | 51 | 113 |
| 23 | Form x86! (4, 4) · retest 3 | 0.682355 | 51 | 106 |
| 24 | Form x86! (4, 4) · sweep | 0.685817 | 51 | 67 |
| 25 | Form x86! (4, 4) · retest 5 | 0.685826 | 51 | 110 |
| 26 | Form x86! (4, 4) · retest 11 | 0.685991 | 51 | 118 |
| 27 | Form x86! (4, 5) · sweep | 0.689633 | 51 | 56 |
| 28 | Form x86! (4, 4) · retest 12 | 0.689805 | 51 | 119 |
| 29 | Form x86! (0, 5) · sweep | 0.690509 | 51 | 100 |
| 30 | Form x86! (3, 5) · sweep | 0.690517 | 51 | 58 |
| 31 | Form x86! (6, 5) · sweep | 0.691797 | 51 | 95 |
| 32 | Form x86! (5, 6) · sweep | 0.694187 | 51 | 59 |
| 33 | Form x86! (4, 2) · sweep | 0.696450 | 51 | 91 |
| 34 | Form x86! (4, 0) · sweep | 0.697213 | 51 | 42 |
| 35 | Form x86! (5, 2) · sweep | 0.697264 | 51 | 60 |
| 36 | Form x86! (4, 7) · sweep | 0.697665 | 51 | 43 |
| 37 | Form x86! (4, 3) · sweep | 0.698063 | 51 | 90 |
| 38 | Form x86! (4, 1) · sweep | 0.699024 | 51 | 66 |
| 39 | Form x86! (5, 3) · sweep | 0.699097 | 51 | 68 |
| 40 | Form x86! (7, 7) · sweep | 0.706220 | 51 | 96 |
| 41 | Form x86! (6, 1) · sweep | 0.706856 | 51 | 99 |
| 42 | Form x86! (1, 6) · sweep | 0.706905 | 51 | 45 |
| 43 | Form x86! (0, 0) · retest 5 | 0.707029 | 51 | 115 |
| 44 | Form x86! (0, 6) · sweep | 0.707206 | 51 | 102 |
| 45 | Form x86! (6, 7) · sweep | 0.707556 | 51 | 94 |
| 46 | Form x86! (0, 7) · sweep | 0.707746 | 51 | 39 |
| 47 | Form x86! (0, 1) · sweep | 0.707932 | 51 | 57 |
| 48 | Form x86! (0, 0) · retest 4 | 0.707982 | 51 | 114 |
| 49 | Form x86! (2, 6) · sweep | 0.708329 | 51 | 40 |
| 50 | Form x86! (2, 1) · sweep | 0.708448 | 51 | 101 |
| 51 | Form x86! (3, 6) · sweep | 0.709012 | 51 | 41 |
| 52 | Form x86! (0, 0) · retest 6 | 0.709105 | 51 | 120 |
| 53 | Form x86! (2, 3) · sweep | 0.709133 | 51 | 54 |
| 54 | Form x86! (0, 0) · retest 3 | 0.709167 | 51 | 109 |
| 55 | Form x86! (0, 0) · retest 1 | 0.709489 | 51 | 103 |
| 56 | Form x86! (0, 0) · retest 2 | 0.709599 | 51 | 108 |
| 57 | Form x86! (1, 3) · sweep | 0.710269 | 51 | 44 |
| 58 | Form x86! (7, 3) · sweep | 0.710760 | 51 | 46 |
| 59 | Form x86! (5, 4) · sweep | 0.713310 | 51 | 64 |
| 60 | Form x86! (4, 4) · retest 6 | 0.714977 | 51 | 111 |
| 61 | Form x86! (3, 2) · sweep | 0.719058 | 51 | 98 |
| 62 | Form x86! (5, 5) · sweep | 0.719502 | 51 | 82 |
| 63 | Form x86! (7, 6) · sweep | 0.725207 | 51 | 97 |
| 64 | Form x86! (0, 4) · sweep | 0.726825 | 51 | 75 |
| 65 | Form x86! (6, 4) · sweep | 0.727012 | 51 | 49 |
| 66 | Form x86! (1, 4) · sweep | 0.727476 | 51 | 48 |
| 67 | Form x86! (7, 5) · sweep | 0.727719 | 51 | 77 |
| 68 | Form x86! (3, 4) · sweep | 0.729631 | 51 | 72 |
| 69 | Form x86! (2, 5) · sweep | 0.730029 | 51 | 89 |
| 70 | Form x86! (2, 4) · sweep | 0.730682 | 51 | 73 |
| 71 | Form x86! (1, 5) · sweep | 0.731880 | 51 | 62 |
| 72 | Form x86! (7, 4) · sweep | 0.732459 | 51 | 84 |
| 73 | Form x86! (5, 0) · sweep | 0.734769 | 51 | 74 |
| 74 | Form x86! (5, 1) · sweep | 0.735629 | 51 | 55 |
| 75 | Form x86! (5, 7) · sweep | 0.739966 | 51 | 80 |
| 76 | Form x86! (7, 2) · sweep | 0.744840 | 51 | 51 |
| 77 | Form x86! (3, 0) · sweep | 0.744848 | 51 | 92 |
| 78 | Form x86! (3, 1) · sweep | 0.744939 | 51 | 65 |
| 79 | Form x86! (6, 0) · sweep | 0.744997 | 51 | 53 |
| 80 | Form x86! (7, 0) · sweep | 0.745065 | 51 | 76 |
| 81 | Form x86! (3, 7) · sweep | 0.745279 | 51 | 69 |
| 82 | Form x86! (6, 2) · sweep | 0.745541 | 51 | 88 |
| 83 | Form x86! (2, 0) · sweep | 0.746607 | 51 | 50 |
| 84 | Form x86! (1, 7) · sweep | 0.746631 | 51 | 81 |
| 85 | Form x86! (2, 2) · sweep | 0.746649 | 51 | 61 |
| 86 | Form x86! (6, 6) · sweep | 0.746888 | 51 | 70 |
| 87 | Form x86! (0, 3) · sweep | 0.747504 | 51 | 87 |
| 88 | Form x86! (7, 1) · sweep | 0.748777 | 51 | 71 |
| 89 | Form x86! (0, 2) · sweep | 0.749188 | 51 | 93 |
| 90 | Form x86! (2, 7) · sweep | 0.750794 | 51 | 52 |
| 91 | Form x86! (6, 3) · sweep | 0.750843 | 51 | 83 |
| 92 | Form x86! (1, 2) · sweep | 0.752135 | 51 | 86 |
| 93 | Form x86! (1, 1) · sweep | 0.753067 | 51 | 63 |
| 94 | Form x86! (1, 0) · sweep | 0.753713 | 51 | 85 |
| 95 | Form x86! (4, 6) · sweep | 0.754096 | 51 | 47 |
| 96 | Form x86! (3, 3) · sweep | 0.754432 | 51 | 78 |
| 97 | Form x86! (0, 0) · sweep | 0.756191 | 51 | 79 |
| 98 | C++ AVX2 Myers | 1.210270 | 31 | 23 |
| 99 | Zig AVX2 Myers | 1.943220 | 3 | 1 |
| 100 | LLVM IR | 2.187680 | 3 | 2 |
| 101 | Rust (edlib) | 2.711577 | 33 | 18 |
| 102 | Mk SIMD | 17.874354 | 3 | 4 |
| 103 | ObjC | 44.577987 | 3 | 13 |
| 104 | C++ scalar | 94.270600 | 5 | 19 |
| 105 | scalar x86-64 | 105.015000 | 5 | 20 |
| 106 | Mk scalar | 107.665255 | 3 | 3 |
| 107 | Swift | 111.946122 | 3 | 6 |
| 108 | Form asm! | 125.579000 | 5 | 22 |
| 109 | C | 127.749031 | 3 | 5 |
| 110 | Go | 146.391886 | 3 | 12 |
| 111 | Form Sys | 150.076000 | 5 | 21 |
| 112 | Zig | 154.627582 | 3 | 7 |
| 113 | Bun | 198.861764 | 3 | 10 |
| 114 | Deno | 204.555136 | 3 | 9 |
| 115 | Bun compiled | 205.677306 | 3 | 11 |
| 116 | Node | 325.554634 | 3 | 8 |
| 117 | PHP JIT | 1502.162488 | 3 | 15 |
| 118 | PHP | 3498.266493 | 3 | 14 |
| 119 | Ruby | 6666.406241 | 3 | 17 |
| 120 | Python | 11525.285821 | 3 | 16 |

History session: `b9ee9b42aa7244058d82087dd656c1eb`. GPU screening time is excluded because it does not compute edit distances.
