# Levenshtein · all runs

Intel(R) Core(TM) Ultra X9 388H · CPU 3 · 72 words · 2,556 pairs · checksum 554,324

25 main entries + 64 mask trials + 18 retests + 12 batch runs = **119 timed groups**. Times in ms. Lower is better.

## Main leaderboard

| Rank | Implementation | Median ms |
|---:|---|---:|
| 1 | Form Sys AVX2 Myers (Super Optimization) | 0.6534 |
| 2 | Form x86! AVX2 Myers (Super Optimization) | 0.6545 |
| 3 | Form asm! AVX2 Myers (Super Optimization) | 0.6552 |
| 4 | C++ AVX2 Myers | 1.2242 |
| 5 | LLVM IR | 2.1115 |
| 6 | Mk SIMD | 13.7517 |
| 7 | ObjC | 33.2713 |
| 8 | Rust | 62.3760 |
| 9 | scalar x86-64 | 76.7958 |
| 10 | C++ scalar | 79.4733 |
| 11 | Swift | 81.0068 |
| 12 | Mk scalar | 83.2424 |
| 13 | C | 87.7185 |
| 14 | Go | 108.8645 |
| 15 | Form Sys | 126.5730 |
| 16 | Form asm! | 126.6970 |
| 17 | Zig | 135.5473 |
| 18 | Deno | 165.5456 |
| 19 | Bun compiled | 173.9943 |
| 20 | Bun | 177.5122 |
| 21 | Node | 265.1963 |
| 22 | PHP JIT | 1271.8772 |
| 23 | PHP | 2918.0574 |
| 24 | Ruby | 5267.3348 |
| 25 | Python | 6079.7401 |
| — | Blood | no public compiler found |
| — | ASM AVX-512 | AVX-512F unavailable |

All three Form AVX2 rows use byte-identical Myers loops and the same batch planner. Each median covers 33 interleaved calls. The plain Sys and asm! rows are the original scalar dynamic programs.

Form x86!, C++ AVX2 and LLVM IR use Myers. The scalar and Mk SIMD entries use Wagner-Fischer. These are local implementations, not a reproduction of the chart.

## Form x86! · all 64 mask pairs (Super Optimization search)

Row = first mask, column = second mask. Each cell is a 51-call median with planned batches. (0, 0) is the original mask sequence, (0, 4) changes the second mask and (4, 4) changes both. The fastest sweep result is **not** an independent confirmation.

| First / second | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| 0 | 0.7389 | 0.7350 | 0.7377 | 0.7368 | 0.7715 | 0.6950 | 0.7370 | 0.7362 |
| 1 | 0.7407 | 0.7366 | 0.7397 | 0.7033 | 0.7004 | 0.6956 | 0.6904 | 0.7354 |
| 2 | 0.7326 | 0.7366 | 0.7356 | 0.7364 | 0.7738 | 0.6950 | 0.7358 | 0.7338 |
| 3 | 0.7392 | 0.7344 | 0.7352 | 0.7375 | 0.7720 | 0.6957 | 0.7402 | 0.7661 |
| 4 | 0.6918 | 0.6915 | 0.6936 | 0.6928 | 0.6562 | 0.6517 | 0.6536 | 0.6924 |
| 5 | 0.7659 | 0.6922 | 0.6957 | 0.7625 | 0.6561 | 0.6554 | 0.6907 | 0.6978 |
| 6 | 0.7306 | 0.7332 | 0.7353 | 0.8077 | 0.6657 | 0.6977 | 0.7477 | 0.7333 |
| 7 | 0.8086 | 0.8164 | 0.7369 | 0.7118 | 0.7042 | 0.6958 | 0.7389 | 0.7328 |

## Retests and batch runs

Each listed number is a separate 51-call median, in execution order within its row. Retests alternate the original, current and sweep winner. If the winner duplicates either, all repeats are retained. Batch runs use both optimized masks.

| Form x86! | Median of medians | Every run (ms) |
|---|---:|---|
| (0, 0) | 0.7360 | 0.7374, 0.7362, 0.7348, 0.7357, 0.7396, 0.7357 |
| (4, 4) | 0.6545 | 0.6563, 0.6548, 0.6543, 0.6535, 0.6551, 0.6542 |
| (4, 5) | 0.6534 | 0.6555, 0.6535, 0.6534, 0.6545, 0.6517, 0.6520 |
| fixed | 0.8757 | 0.8746, 0.8773, 0.8744, 0.8767, 0.8786, 0.8742 |
| planned | 0.6526 | 0.6529, 0.6521, 0.6538, 0.6542, 0.6515, 0.6523 |

## Combined ranking · every timed group

Repeats are measurements of the same kernel, not additional languages. Order is the timing group’s position in this session. CPU frequency and load can change between groups.

| Rank | Implementation / trial | Median ms | Calls | Order |
|---:|---|---:|---:|---:|
| 1 | Form x86! planned batches · run 5 (Super Optimization) | 0.651466 | 51 | 35 |
| 2 | Form x86! (4, 5) · retest 5 | 0.651684 | 51 | 116 |
| 3 | Form x86! (4, 5) · sweep | 0.651690 | 51 | 55 |
| 4 | Form x86! (4, 5) · retest 6 | 0.651960 | 51 | 117 |
| 5 | Form x86! planned batches · run 2 (Super Optimization) | 0.652095 | 51 | 28 |
| 6 | Form x86! planned batches · run 6 (Super Optimization) | 0.652340 | 51 | 36 |
| 7 | Form x86! planned batches · run 1 (Super Optimization) | 0.652914 | 51 | 27 |
| 8 | Form x86! (4, 5) · retest 3 | 0.653419 | 51 | 110 |
| 9 | Form Sys AVX2 Myers (Super Optimization) | 0.653434 | 33 | 23 |
| 10 | Form x86! (4, 5) · retest 2 | 0.653480 | 51 | 105 |
| 11 | Form x86! (4, 4) · retest 4 | 0.653530 | 51 | 112 |
| 12 | Form x86! (4, 6) · sweep | 0.653636 | 51 | 46 |
| 13 | Form x86! planned batches · run 3 (Super Optimization) | 0.653789 | 51 | 31 |
| 14 | Form x86! (4, 4) · retest 6 | 0.654204 | 51 | 118 |
| 15 | Form x86! planned batches · run 4 (Super Optimization) | 0.654212 | 51 | 32 |
| 16 | Form x86! (4, 4) · retest 3 | 0.654283 | 51 | 109 |
| 17 | Form x86! (4, 5) · retest 4 | 0.654476 | 51 | 111 |
| 18 | Form x86! AVX2 Myers (Super Optimization) | 0.654513 | 33 | 25 |
| 19 | Form x86! (4, 4) · retest 2 | 0.654801 | 51 | 106 |
| 20 | Form x86! (4, 4) · retest 5 | 0.655061 | 51 | 115 |
| 21 | Form asm! AVX2 Myers (Super Optimization) | 0.655160 | 33 | 24 |
| 22 | Form x86! (5, 5) · sweep | 0.655398 | 51 | 81 |
| 23 | Form x86! (4, 5) · retest 1 | 0.655530 | 51 | 104 |
| 24 | Form x86! (5, 4) · sweep | 0.656079 | 51 | 63 |
| 25 | Form x86! (4, 4) · sweep | 0.656248 | 51 | 66 |
| 26 | Form x86! (4, 4) · retest 1 | 0.656338 | 51 | 103 |
| 27 | Form x86! (6, 4) · sweep | 0.665717 | 51 | 48 |
| 28 | Form x86! (1, 6) · sweep | 0.690388 | 51 | 44 |
| 29 | Form x86! (5, 6) · sweep | 0.690724 | 51 | 58 |
| 30 | Form x86! (4, 1) · sweep | 0.691505 | 51 | 65 |
| 31 | Form x86! (4, 0) · sweep | 0.691779 | 51 | 41 |
| 32 | Form x86! (5, 1) · sweep | 0.692249 | 51 | 54 |
| 33 | Form x86! (4, 7) · sweep | 0.692448 | 51 | 42 |
| 34 | Form x86! (4, 3) · sweep | 0.692806 | 51 | 89 |
| 35 | Form x86! (4, 2) · sweep | 0.693560 | 51 | 90 |
| 36 | Form x86! (0, 5) · sweep | 0.695036 | 51 | 99 |
| 37 | Form x86! (2, 5) · sweep | 0.695048 | 51 | 88 |
| 38 | Form x86! (1, 5) · sweep | 0.695606 | 51 | 61 |
| 39 | Form x86! (5, 2) · sweep | 0.695670 | 51 | 59 |
| 40 | Form x86! (3, 5) · sweep | 0.695704 | 51 | 57 |
| 41 | Form x86! (7, 5) · sweep | 0.695846 | 51 | 76 |
| 42 | Form x86! (6, 5) · sweep | 0.697708 | 51 | 94 |
| 43 | Form x86! (5, 7) · sweep | 0.697772 | 51 | 79 |
| 44 | Form x86! (1, 4) · sweep | 0.700362 | 51 | 47 |
| 45 | Form x86! (1, 3) · sweep | 0.703263 | 51 | 43 |
| 46 | Form x86! (7, 4) · sweep | 0.704219 | 51 | 83 |
| 47 | Form x86! (7, 3) · sweep | 0.711752 | 51 | 45 |
| 48 | Form x86! (6, 0) · sweep | 0.730618 | 51 | 52 |
| 49 | Form x86! (2, 0) · sweep | 0.732600 | 51 | 49 |
| 50 | Form x86! (7, 7) · sweep | 0.732808 | 51 | 95 |
| 51 | Form x86! (6, 1) · sweep | 0.733200 | 51 | 98 |
| 52 | Form x86! (6, 7) · sweep | 0.733276 | 51 | 93 |
| 53 | Form x86! (2, 7) · sweep | 0.733821 | 51 | 51 |
| 54 | Form x86! (3, 1) · sweep | 0.734389 | 51 | 64 |
| 55 | Form x86! (0, 0) · retest 3 | 0.734835 | 51 | 108 |
| 56 | Form x86! (0, 1) · sweep | 0.735023 | 51 | 56 |
| 57 | Form x86! (3, 2) · sweep | 0.735179 | 51 | 97 |
| 58 | Form x86! (6, 2) · sweep | 0.735281 | 51 | 87 |
| 59 | Form x86! (1, 7) · sweep | 0.735397 | 51 | 80 |
| 60 | Form x86! (2, 2) · sweep | 0.735566 | 51 | 60 |
| 61 | Form x86! (0, 0) · retest 6 | 0.735715 | 51 | 119 |
| 62 | Form x86! (0, 0) · retest 4 | 0.735738 | 51 | 113 |
| 63 | Form x86! (2, 6) · sweep | 0.735789 | 51 | 39 |
| 64 | Form x86! (0, 0) · retest 2 | 0.736179 | 51 | 107 |
| 65 | Form x86! (0, 7) · sweep | 0.736220 | 51 | 38 |
| 66 | Form x86! (2, 3) · sweep | 0.736407 | 51 | 53 |
| 67 | Form x86! (2, 1) · sweep | 0.736594 | 51 | 100 |
| 68 | Form x86! (1, 1) · sweep | 0.736634 | 51 | 62 |
| 69 | Form x86! (0, 3) · sweep | 0.736784 | 51 | 86 |
| 70 | Form x86! (7, 2) · sweep | 0.736930 | 51 | 50 |
| 71 | Form x86! (0, 6) · sweep | 0.736952 | 51 | 101 |
| 72 | Form x86! (0, 0) · retest 1 | 0.737419 | 51 | 102 |
| 73 | Form x86! (3, 3) · sweep | 0.737547 | 51 | 77 |
| 74 | Form x86! (0, 2) · sweep | 0.737674 | 51 | 92 |
| 75 | Form x86! (0, 0) · sweep | 0.738879 | 51 | 78 |
| 76 | Form x86! (7, 6) · sweep | 0.738906 | 51 | 96 |
| 77 | Form x86! (3, 0) · sweep | 0.739179 | 51 | 91 |
| 78 | Form x86! (0, 0) · retest 5 | 0.739620 | 51 | 114 |
| 79 | Form x86! (1, 2) · sweep | 0.739708 | 51 | 85 |
| 80 | Form x86! (3, 6) · sweep | 0.740199 | 51 | 40 |
| 81 | Form x86! (1, 0) · sweep | 0.740701 | 51 | 84 |
| 82 | Form x86! (6, 6) · sweep | 0.747696 | 51 | 69 |
| 83 | Form x86! (5, 3) · sweep | 0.762494 | 51 | 67 |
| 84 | Form x86! (5, 0) · sweep | 0.765923 | 51 | 73 |
| 85 | Form x86! (3, 7) · sweep | 0.766137 | 51 | 68 |
| 86 | Form x86! (0, 4) · sweep | 0.771504 | 51 | 74 |
| 87 | Form x86! (3, 4) · sweep | 0.772016 | 51 | 71 |
| 88 | Form x86! (2, 4) · sweep | 0.773776 | 51 | 72 |
| 89 | Form x86! (6, 3) · sweep | 0.807699 | 51 | 82 |
| 90 | Form x86! (7, 0) · sweep | 0.808599 | 51 | 75 |
| 91 | Form x86! (7, 1) · sweep | 0.816438 | 51 | 70 |
| 92 | Form x86! fixed batches · run 6 (Super Optimization) | 0.874192 | 51 | 37 |
| 93 | Form x86! fixed batches · run 3 (Super Optimization) | 0.874356 | 51 | 30 |
| 94 | Form x86! fixed batches · run 1 (Super Optimization) | 0.874566 | 51 | 26 |
| 95 | Form x86! fixed batches · run 4 (Super Optimization) | 0.876748 | 51 | 33 |
| 96 | Form x86! fixed batches · run 2 (Super Optimization) | 0.877296 | 51 | 29 |
| 97 | Form x86! fixed batches · run 5 (Super Optimization) | 0.878600 | 51 | 34 |
| 98 | C++ AVX2 Myers | 1.224180 | 31 | 22 |
| 99 | LLVM IR | 2.111460 | 3 | 1 |
| 100 | Mk SIMD | 13.751672 | 3 | 3 |
| 101 | ObjC | 33.271303 | 3 | 13 |
| 102 | Rust | 62.375993 | 3 | 5 |
| 103 | scalar x86-64 | 76.795800 | 5 | 19 |
| 104 | C++ scalar | 79.473300 | 5 | 18 |
| 105 | Swift | 81.006775 | 3 | 6 |
| 106 | Mk scalar | 83.242374 | 3 | 2 |
| 107 | C | 87.718469 | 3 | 4 |
| 108 | Go | 108.864506 | 3 | 12 |
| 109 | Form Sys | 126.573000 | 5 | 20 |
| 110 | Form asm! | 126.697000 | 5 | 21 |
| 111 | Zig | 135.547328 | 3 | 7 |
| 112 | Deno | 165.545557 | 3 | 9 |
| 113 | Bun compiled | 173.994347 | 3 | 11 |
| 114 | Bun | 177.512198 | 3 | 10 |
| 115 | Node | 265.196260 | 3 | 8 |
| 116 | PHP JIT | 1271.877214 | 3 | 15 |
| 117 | PHP | 2918.057364 | 3 | 14 |
| 118 | Ruby | 5267.334756 | 3 | 17 |
| 119 | Python | 6079.740126 | 3 | 16 |

History session: `ce3c84c166574e71a1753613ce8268fc`. GPU screening time is excluded because it does not compute edit distances.
