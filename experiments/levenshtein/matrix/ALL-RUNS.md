# Levenshtein · all runs

Intel(R) Core(TM) Ultra X9 388H · CPU 3 · 72 words · 2,556 pairs · checksum 554,324

26 main entries + 64 mask trials + 18 retests + 12 batch runs = **120 timed groups**. Times in ms. Lower is better.

## Main leaderboard

| Rank | Implementation | Median ms |
|---:|---|---:|
| 1 | Form Sys AVX2 Myers (Super Optimization) | 0.3072 |
| 2 | Form x86! AVX2 Myers (Super Optimization) | 0.3076 |
| 3 | Form asm! AVX2 Myers (Super Optimization) | 0.3077 |
| 4 | Zig AVX2 Myers | 1.1633 |
| 5 | LLVM IR | 1.3277 |
| 6 | C++ AVX2 Myers | 1.3436 |
| 7 | Rust (edlib) | 3.7345 |
| 8 | Mk SIMD | 9.3189 |
| 9 | ObjC | 39.7876 |
| 10 | Mk scalar | 58.8505 |
| 11 | Swift | 64.0120 |
| 12 | C | 68.6669 |
| 13 | scalar x86-64 | 79.3396 |
| 14 | C++ scalar | 79.3881 |
| 15 | Zig | 108.9549 |
| 16 | Go | 134.7318 |
| 17 | Form Sys | 139.3090 |
| 18 | Form asm! | 141.9100 |
| 19 | Deno | 156.9883 |
| 20 | Bun compiled | 158.0036 |
| 21 | Bun | 160.7324 |
| 22 | Node | 229.3614 |
| 23 | PHP JIT | 974.5925 |
| 24 | PHP | 2401.2752 |
| 25 | Ruby | 5055.5107 |
| 26 | Python | 6970.4658 |
| — | Blood | no public compiler found |
| — | ASM AVX-512 | AVX-512F unavailable |

All three Form AVX2 rows use byte-identical Myers loops and the same batch planner. Each median covers 33 interleaved calls. The plain Sys and asm! rows are the original scalar dynamic programs.

The three main Form rows use a timed shared C++ driver with repeated-byte counting, a 16-lane wildcard subsequence certificate, skewed clipping and checked adaptive equal-length corridors. Failed certificates fall back to Myers. Historical mask trials use different controls.

The nine equal-length 750-byte words use overlapping triple windows on the main Form paths. Their 36 pairs take nine vector text sweeps per block instead of twelve. The historical mask controls do not use this specialization.

The shared C++ driver builds six overlapping pattern lanes with AVX2 compares and movemasks when the observed byte range is narrow. Alphabet detection and profile construction are timed.

The Form equal-length suffix kernel tightens its right edge after each block using the minimum accumulated excess across all lanes. The original half-width fallback remains available.

Rust (edlib) uses unmodified rust-edlib 0.7.1 with a maximum-length hint, not a cutoff. This is the fastest independent Rust candidate tested, not the Form-derived Rust port. All 33 measured result lists were checked pairwise against scalar DP.

Zig AVX2 Myers uses a Zig four-lane kernel with the same C++ driver and pairwise checks as LLVM IR. Zig without AVX2 in the label is the separate scalar DP baseline.

Form x86!, C++ AVX2 and LLVM IR use Myers. The scalar and Mk SIMD entries use Wagner-Fischer. These are local implementations, not a reproduction of the chart.

## Form x86! · all 64 mask pairs (Super Optimization search)

Main Form rows and batch runs use asymmetric horizontal encoding. This historical mask sweep reconstructs the old symmetric joint recurrence. (4, 4) here is the prior control, not the new default. See discovery/retest.py for matched comparisons.

Row = first mask, column = second mask. Each cell is a 51-call median with planned batches. (0, 0) is the original mask sequence, (0, 4) changes the second mask and (4, 4) changes both. The fastest sweep result is **not** an independent confirmation.

| First / second | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| 0 | 0.4787 | 0.4793 | 0.5163 | 0.5153 | 0.4668 | 0.5032 | 0.5158 | 0.4791 |
| 1 | 0.5159 | 0.4798 | 0.5156 | 0.4800 | 0.4645 | 0.4662 | 0.4788 | 0.4957 |
| 2 | 0.4799 | 0.5167 | 0.4796 | 0.4593 | 0.4667 | 0.5044 | 0.4796 | 0.4804 |
| 3 | 0.5167 | 0.4795 | 0.5163 | 0.4796 | 0.4668 | 0.4674 | 0.4792 | 0.4794 |
| 4 | 0.4707 | 0.4704 | 0.5075 | 0.5072 | 0.4598 | 0.4585 | 0.4270 | 0.4711 |
| 5 | 0.4706 | 0.4705 | 0.4711 | 0.4708 | 0.4583 | 0.4948 | 0.4705 | 0.5068 |
| 6 | 0.4780 | 0.5146 | 0.4792 | 0.5143 | 0.4650 | 0.5034 | 0.4775 | 0.5147 |
| 7 | 0.4781 | 0.4788 | 0.4784 | 0.4792 | 0.5025 | 0.4658 | 0.5146 | 0.5154 |

## Retests and batch runs

Each listed number is a separate 51-call median, in execution order within its row. Retests alternate the original, symmetric control and sweep winner. If the winner duplicates either, all repeats are retained.

| Form x86! | Median of medians | Every run (ms) |
|---|---:|---|
| (0, 0) | 0.4793 | 0.5164, 0.4793, 0.4790, 0.4793, 0.4792, 0.4796 |
| (4, 4) | 0.4590 | 0.4673, 0.4602, 0.4595, 0.4584, 0.4583, 0.4580 |
| (4, 6) | 0.4695 | 0.4698, 0.4693, 0.4694, 0.4735, 0.4695, 0.4695 |
| fixed | 0.4768 | 0.4768, 0.4768, 0.4765, 0.4767, 0.4773, 0.4769 |
| planned | 0.2864 | 0.2862, 0.2865, 0.2865, 0.2864, 0.2863, 0.2866 |

## Combined ranking · every timed group

Repeats are measurements of the same kernel, not additional languages. Order is the timing group’s position in this session. CPU frequency and load can change between groups.

| Rank | Implementation / trial | Median ms | Calls | Order |
|---:|---|---:|---:|---:|
| 1 | Form x86! planned batches · run 1 (Super Optimization) | 0.286248 | 51 | 28 |
| 2 | Form x86! planned batches · run 5 (Super Optimization) | 0.286259 | 51 | 36 |
| 3 | Form x86! planned batches · run 4 (Super Optimization) | 0.286430 | 51 | 33 |
| 4 | Form x86! planned batches · run 2 (Super Optimization) | 0.286458 | 51 | 29 |
| 5 | Form x86! planned batches · run 3 (Super Optimization) | 0.286489 | 51 | 32 |
| 6 | Form x86! planned batches · run 6 (Super Optimization) | 0.286628 | 51 | 37 |
| 7 | Form Sys AVX2 Myers (Super Optimization) | 0.307240 | 33 | 24 |
| 8 | Form x86! AVX2 Myers (Super Optimization) | 0.307592 | 33 | 26 |
| 9 | Form asm! AVX2 Myers (Super Optimization) | 0.307686 | 33 | 25 |
| 10 | Form x86! (4, 6) · sweep | 0.427037 | 51 | 47 |
| 11 | Form x86! (4, 4) · retest 6 | 0.457991 | 51 | 119 |
| 12 | Form x86! (4, 4) · retest 5 | 0.458274 | 51 | 116 |
| 13 | Form x86! (5, 4) · sweep | 0.458324 | 51 | 64 |
| 14 | Form x86! (4, 4) · retest 4 | 0.458447 | 51 | 113 |
| 15 | Form x86! (4, 5) · sweep | 0.458526 | 51 | 56 |
| 16 | Form x86! (2, 3) · sweep | 0.459339 | 51 | 54 |
| 17 | Form x86! (4, 4) · retest 3 | 0.459500 | 51 | 110 |
| 18 | Form x86! (4, 4) · sweep | 0.459821 | 51 | 67 |
| 19 | Form x86! (4, 4) · retest 2 | 0.460248 | 51 | 107 |
| 20 | Form x86! (1, 4) · sweep | 0.464531 | 51 | 48 |
| 21 | Form x86! (6, 4) · sweep | 0.464961 | 51 | 49 |
| 22 | Form x86! (7, 5) · sweep | 0.465789 | 51 | 77 |
| 23 | Form x86! (1, 5) · sweep | 0.466154 | 51 | 62 |
| 24 | Form x86! (2, 4) · sweep | 0.466657 | 51 | 73 |
| 25 | Form x86! (0, 4) · sweep | 0.466841 | 51 | 75 |
| 26 | Form x86! (3, 4) · sweep | 0.466842 | 51 | 72 |
| 27 | Form x86! (4, 4) · retest 1 | 0.467347 | 51 | 104 |
| 28 | Form x86! (3, 5) · sweep | 0.467444 | 51 | 58 |
| 29 | Form x86! (4, 6) · retest 2 | 0.469274 | 51 | 106 |
| 30 | Form x86! (4, 6) · retest 3 | 0.469412 | 51 | 111 |
| 31 | Form x86! (4, 6) · retest 6 | 0.469518 | 51 | 118 |
| 32 | Form x86! (4, 6) · retest 5 | 0.469542 | 51 | 117 |
| 33 | Form x86! (4, 6) · retest 1 | 0.469768 | 51 | 105 |
| 34 | Form x86! (4, 1) · sweep | 0.470445 | 51 | 66 |
| 35 | Form x86! (5, 1) · sweep | 0.470459 | 51 | 55 |
| 36 | Form x86! (5, 6) · sweep | 0.470479 | 51 | 59 |
| 37 | Form x86! (5, 0) · sweep | 0.470561 | 51 | 74 |
| 38 | Form x86! (4, 0) · sweep | 0.470690 | 51 | 42 |
| 39 | Form x86! (5, 3) · sweep | 0.470761 | 51 | 68 |
| 40 | Form x86! (4, 7) · sweep | 0.471087 | 51 | 43 |
| 41 | Form x86! (5, 2) · sweep | 0.471146 | 51 | 60 |
| 42 | Form x86! (4, 6) · retest 4 | 0.473482 | 51 | 112 |
| 43 | Form x86! fixed batches · run 3 (Super Optimization) | 0.476468 | 51 | 31 |
| 44 | Form x86! fixed batches · run 4 (Super Optimization) | 0.476694 | 51 | 34 |
| 45 | Form x86! fixed batches · run 2 (Super Optimization) | 0.476758 | 51 | 30 |
| 46 | Form x86! fixed batches · run 1 (Super Optimization) | 0.476835 | 51 | 27 |
| 47 | Form x86! fixed batches · run 6 (Super Optimization) | 0.476937 | 51 | 38 |
| 48 | Form x86! fixed batches · run 5 (Super Optimization) | 0.477271 | 51 | 35 |
| 49 | Form x86! (6, 6) · sweep | 0.477524 | 51 | 70 |
| 50 | Form x86! (6, 0) · sweep | 0.478023 | 51 | 53 |
| 51 | Form x86! (7, 0) · sweep | 0.478061 | 51 | 76 |
| 52 | Form x86! (7, 2) · sweep | 0.478401 | 51 | 51 |
| 53 | Form x86! (0, 0) · sweep | 0.478727 | 51 | 79 |
| 54 | Form x86! (1, 6) · sweep | 0.478761 | 51 | 45 |
| 55 | Form x86! (7, 1) · sweep | 0.478790 | 51 | 71 |
| 56 | Form x86! (0, 0) · retest 3 | 0.478967 | 51 | 109 |
| 57 | Form x86! (0, 7) · sweep | 0.479139 | 51 | 39 |
| 58 | Form x86! (0, 0) · retest 5 | 0.479182 | 51 | 115 |
| 59 | Form x86! (7, 3) · sweep | 0.479217 | 51 | 46 |
| 60 | Form x86! (6, 2) · sweep | 0.479222 | 51 | 88 |
| 61 | Form x86! (3, 6) · sweep | 0.479234 | 51 | 41 |
| 62 | Form x86! (0, 0) · retest 2 | 0.479272 | 51 | 108 |
| 63 | Form x86! (0, 1) · sweep | 0.479319 | 51 | 57 |
| 64 | Form x86! (0, 0) · retest 4 | 0.479337 | 51 | 114 |
| 65 | Form x86! (3, 7) · sweep | 0.479399 | 51 | 69 |
| 66 | Form x86! (3, 1) · sweep | 0.479488 | 51 | 65 |
| 67 | Form x86! (2, 6) · sweep | 0.479570 | 51 | 40 |
| 68 | Form x86! (0, 0) · retest 6 | 0.479590 | 51 | 120 |
| 69 | Form x86! (2, 2) · sweep | 0.479591 | 51 | 61 |
| 70 | Form x86! (3, 3) · sweep | 0.479592 | 51 | 78 |
| 71 | Form x86! (1, 1) · sweep | 0.479760 | 51 | 63 |
| 72 | Form x86! (2, 0) · sweep | 0.479891 | 51 | 50 |
| 73 | Form x86! (1, 3) · sweep | 0.479951 | 51 | 44 |
| 74 | Form x86! (2, 7) · sweep | 0.480409 | 51 | 52 |
| 75 | Form x86! (5, 5) · sweep | 0.494784 | 51 | 82 |
| 76 | Form x86! (1, 7) · sweep | 0.495672 | 51 | 81 |
| 77 | Form x86! (7, 4) · sweep | 0.502503 | 51 | 84 |
| 78 | Form x86! (0, 5) · sweep | 0.503203 | 51 | 100 |
| 79 | Form x86! (6, 5) · sweep | 0.503448 | 51 | 95 |
| 80 | Form x86! (2, 5) · sweep | 0.504392 | 51 | 89 |
| 81 | Form x86! (5, 7) · sweep | 0.506780 | 51 | 80 |
| 82 | Form x86! (4, 3) · sweep | 0.507170 | 51 | 90 |
| 83 | Form x86! (4, 2) · sweep | 0.507487 | 51 | 91 |
| 84 | Form x86! (6, 3) · sweep | 0.514251 | 51 | 83 |
| 85 | Form x86! (6, 1) · sweep | 0.514614 | 51 | 99 |
| 86 | Form x86! (7, 6) · sweep | 0.514631 | 51 | 97 |
| 87 | Form x86! (6, 7) · sweep | 0.514749 | 51 | 94 |
| 88 | Form x86! (0, 3) · sweep | 0.515302 | 51 | 87 |
| 89 | Form x86! (7, 7) · sweep | 0.515378 | 51 | 96 |
| 90 | Form x86! (1, 2) · sweep | 0.515592 | 51 | 86 |
| 91 | Form x86! (0, 6) · sweep | 0.515787 | 51 | 102 |
| 92 | Form x86! (1, 0) · sweep | 0.515880 | 51 | 85 |
| 93 | Form x86! (0, 2) · sweep | 0.516288 | 51 | 93 |
| 94 | Form x86! (3, 2) · sweep | 0.516311 | 51 | 98 |
| 95 | Form x86! (0, 0) · retest 1 | 0.516441 | 51 | 103 |
| 96 | Form x86! (3, 0) · sweep | 0.516690 | 51 | 92 |
| 97 | Form x86! (2, 1) · sweep | 0.516749 | 51 | 101 |
| 98 | Zig AVX2 Myers | 1.163310 | 3 | 1 |
| 99 | LLVM IR | 1.327750 | 3 | 2 |
| 100 | C++ AVX2 Myers | 1.343630 | 31 | 23 |
| 101 | Rust (edlib) | 3.734505 | 33 | 18 |
| 102 | Mk SIMD | 9.318882 | 3 | 4 |
| 103 | ObjC | 39.787636 | 3 | 13 |
| 104 | Mk scalar | 58.850509 | 3 | 3 |
| 105 | Swift | 64.012044 | 3 | 6 |
| 106 | C | 68.666908 | 3 | 5 |
| 107 | scalar x86-64 | 79.339600 | 5 | 20 |
| 108 | C++ scalar | 79.388100 | 5 | 19 |
| 109 | Zig | 108.954878 | 3 | 7 |
| 110 | Go | 134.731789 | 3 | 12 |
| 111 | Form Sys | 139.309000 | 5 | 21 |
| 112 | Form asm! | 141.910000 | 5 | 22 |
| 113 | Deno | 156.988305 | 3 | 9 |
| 114 | Bun compiled | 158.003607 | 3 | 11 |
| 115 | Bun | 160.732440 | 3 | 10 |
| 116 | Node | 229.361447 | 3 | 8 |
| 117 | PHP JIT | 974.592545 | 3 | 15 |
| 118 | PHP | 2401.275236 | 3 | 14 |
| 119 | Ruby | 5055.510707 | 3 | 17 |
| 120 | Python | 6970.465798 | 3 | 16 |

History session: `b897ed234ea64390a02cafef0e671197`. GPU screening time is excluded because it does not compute edit distances.
