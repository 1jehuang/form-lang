# Levenshtein · all runs

Intel(R) Core(TM) Ultra X9 388H · CPU 3 · 72 words · 2,556 pairs · checksum 554,324

25 main entries + 64 mask trials + 18 retests + 12 batch runs = **119 timed groups**. Times in ms. Lower is better.

## Main leaderboard

| Rank | Implementation | Median ms |
|---:|---|---:|
| 1 | Form asm! AVX2 Myers (Super Optimization) | 0.4347 |
| 2 | Form x86! AVX2 Myers (Super Optimization) | 0.4366 |
| 3 | Form Sys AVX2 Myers (Super Optimization) | 0.4376 |
| 4 | C++ AVX2 Myers | 1.1329 |
| 5 | LLVM IR | 2.2002 |
| 6 | Mk SIMD | 12.6346 |
| 7 | ObjC | 47.2928 |
| 8 | Rust | 72.7464 |
| 9 | C++ scalar | 74.7670 |
| 10 | Swift | 76.1550 |
| 11 | scalar x86-64 | 79.2983 |
| 12 | Mk scalar | 79.8617 |
| 13 | C | 93.1623 |
| 14 | Zig | 116.4222 |
| 15 | Form asm! | 120.5010 |
| 16 | Form Sys | 126.7820 |
| 17 | Go | 154.4483 |
| 18 | Bun compiled | 168.5130 |
| 19 | Bun | 175.0726 |
| 20 | Deno | 177.7533 |
| 21 | Node | 255.4407 |
| 22 | PHP JIT | 1263.5066 |
| 23 | PHP | 3507.9646 |
| 24 | Ruby | 5504.7744 |
| 25 | Python | 6618.4423 |
| — | Blood | no public compiler found |
| — | ASM AVX-512 | AVX-512F unavailable |

All three Form AVX2 rows use byte-identical Myers loops and the same batch planner. Each median covers 33 interleaved calls. The plain Sys and asm! rows are the original scalar dynamic programs.

The three Form AVX2 rows, mask trials and batch controls include a shared C++ repeated-byte shortcut. It resolves 1,521 of 2,556 pairs by counting bytes. The remaining 1,035 pairs use Form Myers. All preprocessing and result assembly are timed.

Form x86!, C++ AVX2 and LLVM IR use Myers. The scalar and Mk SIMD entries use Wagner-Fischer. These are local implementations, not a reproduction of the chart.

## Form x86! · all 64 mask pairs (Super Optimization search)

Row = first mask, column = second mask. Each cell is a 51-call median with planned batches. (0, 0) is the original mask sequence, (0, 4) changes the second mask and (4, 4) changes both. The fastest sweep result is **not** an independent confirmation.

| First / second | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| 0 | 0.7693 | 0.8595 | 0.7329 | 0.7317 | 0.7328 | 0.6976 | 0.7323 | 0.8105 |
| 1 | 0.7422 | 0.8527 | 0.7355 | 0.8547 | 0.8577 | 0.8107 | 0.8657 | 0.7757 |
| 2 | 0.9153 | 0.7331 | 0.8512 | 0.9018 | 0.7346 | 0.6992 | 0.8074 | 0.9060 |
| 3 | 0.7326 | 0.8125 | 0.7368 | 0.7683 | 0.7381 | 0.8115 | 0.8119 | 0.8145 |
| 4 | 0.7656 | 0.7713 | 0.6931 | 0.6928 | 0.7221 | 0.7666 | 0.8529 | 0.7645 |
| 5 | 0.7277 | 0.8455 | 0.8030 | 0.7690 | 0.7236 | 0.6873 | 0.8037 | 0.7284 |
| 6 | 0.9043 | 0.7341 | 0.7337 | 0.7725 | 0.8563 | 0.6993 | 0.7719 | 0.7351 |
| 7 | 0.7703 | 0.7710 | 0.9040 | 0.9401 | 0.7351 | 0.7335 | 0.7344 | 0.7371 |

## Retests and batch runs

Each listed number is a separate 51-call median, in execution order within its row. Retests alternate the original, current and sweep winner. If the winner duplicates either, all repeats are retained. Batch runs use both optimized masks.

| Form x86! | Median of medians | Every run (ms) |
|---|---:|---|
| (0, 0) | 0.7024 | 0.7316, 0.7015, 0.7026, 0.7047, 0.7021, 0.6706 |
| (4, 4) | 0.6298 | 0.6527, 0.6291, 0.6305, 0.6324, 0.6291, 0.6033 |
| (5, 5) | 0.6278 | 0.6301, 0.6313, 0.6297, 0.6259, 0.6211, 0.6021 |
| fixed | 0.6779 | 0.6280, 0.6388, 0.6771, 0.6786, 0.6810, 0.7058 |
| planned | 0.6008 | 0.5521, 0.5518, 0.6026, 0.6029, 0.5990, 0.6157 |

## Combined ranking · every timed group

Repeats are measurements of the same kernel, not additional languages. Order is the timing group’s position in this session. CPU frequency and load can change between groups.

| Rank | Implementation / trial | Median ms | Calls | Order |
|---:|---|---:|---:|---:|
| 1 | Form asm! AVX2 Myers (Super Optimization) | 0.434656 | 33 | 24 |
| 2 | Form x86! AVX2 Myers (Super Optimization) | 0.436581 | 33 | 25 |
| 3 | Form Sys AVX2 Myers (Super Optimization) | 0.437587 | 33 | 23 |
| 4 | Form x86! planned batches · run 2 (Super Optimization) | 0.551843 | 51 | 28 |
| 5 | Form x86! planned batches · run 1 (Super Optimization) | 0.552125 | 51 | 27 |
| 6 | Form x86! planned batches · run 5 (Super Optimization) | 0.599006 | 51 | 35 |
| 7 | Form x86! (5, 5) · retest 6 | 0.602110 | 51 | 117 |
| 8 | Form x86! planned batches · run 3 (Super Optimization) | 0.602590 | 51 | 31 |
| 9 | Form x86! planned batches · run 4 (Super Optimization) | 0.602925 | 51 | 32 |
| 10 | Form x86! (4, 4) · retest 6 | 0.603283 | 51 | 118 |
| 11 | Form x86! planned batches · run 6 (Super Optimization) | 0.615716 | 51 | 36 |
| 12 | Form x86! (5, 5) · retest 5 | 0.621079 | 51 | 116 |
| 13 | Form x86! (5, 5) · retest 4 | 0.625855 | 51 | 111 |
| 14 | Form x86! fixed batches · run 1 (Super Optimization) | 0.628044 | 51 | 26 |
| 15 | Form x86! (4, 4) · retest 2 | 0.629081 | 51 | 106 |
| 16 | Form x86! (4, 4) · retest 5 | 0.629092 | 51 | 115 |
| 17 | Form x86! (5, 5) · retest 3 | 0.629749 | 51 | 110 |
| 18 | Form x86! (5, 5) · retest 1 | 0.630104 | 51 | 104 |
| 19 | Form x86! (4, 4) · retest 3 | 0.630547 | 51 | 109 |
| 20 | Form x86! (5, 5) · retest 2 | 0.631349 | 51 | 105 |
| 21 | Form x86! (4, 4) · retest 4 | 0.632417 | 51 | 112 |
| 22 | Form x86! fixed batches · run 2 (Super Optimization) | 0.638763 | 51 | 29 |
| 23 | Form x86! (4, 4) · retest 1 | 0.652698 | 51 | 103 |
| 24 | Form x86! (0, 0) · retest 6 | 0.670623 | 51 | 119 |
| 25 | Form x86! fixed batches · run 3 (Super Optimization) | 0.677118 | 51 | 30 |
| 26 | Form x86! fixed batches · run 4 (Super Optimization) | 0.678584 | 51 | 33 |
| 27 | Form x86! fixed batches · run 5 (Super Optimization) | 0.680999 | 51 | 34 |
| 28 | Form x86! (5, 5) · sweep | 0.687285 | 51 | 81 |
| 29 | Form x86! (4, 3) · sweep | 0.692804 | 51 | 89 |
| 30 | Form x86! (4, 2) · sweep | 0.693138 | 51 | 90 |
| 31 | Form x86! (0, 5) · sweep | 0.697591 | 51 | 99 |
| 32 | Form x86! (2, 5) · sweep | 0.699216 | 51 | 88 |
| 33 | Form x86! (6, 5) · sweep | 0.699261 | 51 | 94 |
| 34 | Form x86! (0, 0) · retest 2 | 0.701508 | 51 | 107 |
| 35 | Form x86! (0, 0) · retest 5 | 0.702144 | 51 | 114 |
| 36 | Form x86! (0, 0) · retest 3 | 0.702587 | 51 | 108 |
| 37 | Form x86! (0, 0) · retest 4 | 0.704745 | 51 | 113 |
| 38 | Form x86! fixed batches · run 6 (Super Optimization) | 0.705788 | 51 | 37 |
| 39 | Form x86! (4, 4) · sweep | 0.722119 | 51 | 66 |
| 40 | Form x86! (5, 4) · sweep | 0.723628 | 51 | 63 |
| 41 | Form x86! (5, 0) · sweep | 0.727725 | 51 | 73 |
| 42 | Form x86! (5, 7) · sweep | 0.728364 | 51 | 79 |
| 43 | Form x86! (0, 0) · retest 1 | 0.731592 | 51 | 102 |
| 44 | Form x86! (0, 3) · sweep | 0.731738 | 51 | 86 |
| 45 | Form x86! (0, 6) · sweep | 0.732320 | 51 | 101 |
| 46 | Form x86! (3, 0) · sweep | 0.732603 | 51 | 91 |
| 47 | Form x86! (0, 4) · sweep | 0.732794 | 51 | 74 |
| 48 | Form x86! (0, 2) · sweep | 0.732876 | 51 | 92 |
| 49 | Form x86! (2, 1) · sweep | 0.733073 | 51 | 100 |
| 50 | Form x86! (7, 5) · sweep | 0.733537 | 51 | 76 |
| 51 | Form x86! (6, 2) · sweep | 0.733677 | 51 | 87 |
| 52 | Form x86! (6, 1) · sweep | 0.734133 | 51 | 98 |
| 53 | Form x86! (7, 6) · sweep | 0.734382 | 51 | 96 |
| 54 | Form x86! (2, 4) · sweep | 0.734569 | 51 | 72 |
| 55 | Form x86! (6, 7) · sweep | 0.735059 | 51 | 93 |
| 56 | Form x86! (7, 4) · sweep | 0.735114 | 51 | 83 |
| 57 | Form x86! (1, 2) · sweep | 0.735549 | 51 | 85 |
| 58 | Form x86! (3, 2) · sweep | 0.736828 | 51 | 97 |
| 59 | Form x86! (7, 7) · sweep | 0.737117 | 51 | 95 |
| 60 | Form x86! (3, 4) · sweep | 0.738069 | 51 | 71 |
| 61 | Form x86! (1, 0) · sweep | 0.742217 | 51 | 84 |
| 62 | Form x86! (4, 7) · sweep | 0.764528 | 51 | 42 |
| 63 | Form x86! (4, 0) · sweep | 0.765621 | 51 | 41 |
| 64 | Form x86! (4, 5) · sweep | 0.766578 | 51 | 55 |
| 65 | Form x86! (3, 3) · sweep | 0.768336 | 51 | 77 |
| 66 | Form x86! (5, 3) · sweep | 0.768996 | 51 | 67 |
| 67 | Form x86! (0, 0) · sweep | 0.769298 | 51 | 78 |
| 68 | Form x86! (7, 0) · sweep | 0.770287 | 51 | 75 |
| 69 | Form x86! (7, 1) · sweep | 0.770961 | 51 | 70 |
| 70 | Form x86! (4, 1) · sweep | 0.771260 | 51 | 65 |
| 71 | Form x86! (6, 6) · sweep | 0.771908 | 51 | 69 |
| 72 | Form x86! (6, 3) · sweep | 0.772546 | 51 | 82 |
| 73 | Form x86! (1, 7) · sweep | 0.775654 | 51 | 80 |
| 74 | Form x86! (5, 2) · sweep | 0.802978 | 51 | 59 |
| 75 | Form x86! (5, 6) · sweep | 0.803715 | 51 | 58 |
| 76 | Form x86! (2, 6) · sweep | 0.807439 | 51 | 39 |
| 77 | Form x86! (0, 7) · sweep | 0.810545 | 51 | 38 |
| 78 | Form x86! (1, 5) · sweep | 0.810691 | 51 | 61 |
| 79 | Form x86! (3, 5) · sweep | 0.811514 | 51 | 57 |
| 80 | Form x86! (3, 6) · sweep | 0.811896 | 51 | 40 |
| 81 | Form x86! (3, 1) · sweep | 0.812511 | 51 | 64 |
| 82 | Form x86! (3, 7) · sweep | 0.814536 | 51 | 68 |
| 83 | Form x86! (5, 1) · sweep | 0.845534 | 51 | 54 |
| 84 | Form x86! (2, 2) · sweep | 0.851163 | 51 | 60 |
| 85 | Form x86! (1, 1) · sweep | 0.852668 | 51 | 62 |
| 86 | Form x86! (4, 6) · sweep | 0.852903 | 51 | 46 |
| 87 | Form x86! (1, 3) · sweep | 0.854724 | 51 | 43 |
| 88 | Form x86! (6, 4) · sweep | 0.856252 | 51 | 48 |
| 89 | Form x86! (1, 4) · sweep | 0.857682 | 51 | 47 |
| 90 | Form x86! (0, 1) · sweep | 0.859500 | 51 | 56 |
| 91 | Form x86! (1, 6) · sweep | 0.865676 | 51 | 44 |
| 92 | Form x86! (2, 3) · sweep | 0.901844 | 51 | 53 |
| 93 | Form x86! (7, 2) · sweep | 0.904029 | 51 | 50 |
| 94 | Form x86! (6, 0) · sweep | 0.904302 | 51 | 52 |
| 95 | Form x86! (2, 7) · sweep | 0.905961 | 51 | 51 |
| 96 | Form x86! (2, 0) · sweep | 0.915283 | 51 | 49 |
| 97 | Form x86! (7, 3) · sweep | 0.940119 | 51 | 45 |
| 98 | C++ AVX2 Myers | 1.132880 | 31 | 22 |
| 99 | LLVM IR | 2.200240 | 3 | 1 |
| 100 | Mk SIMD | 12.634593 | 3 | 3 |
| 101 | ObjC | 47.292823 | 3 | 13 |
| 102 | Rust | 72.746433 | 3 | 5 |
| 103 | C++ scalar | 74.767000 | 5 | 18 |
| 104 | Swift | 76.154966 | 3 | 6 |
| 105 | scalar x86-64 | 79.298300 | 5 | 19 |
| 106 | Mk scalar | 79.861695 | 3 | 2 |
| 107 | C | 93.162322 | 3 | 4 |
| 108 | Zig | 116.422182 | 3 | 7 |
| 109 | Form asm! | 120.501000 | 5 | 21 |
| 110 | Form Sys | 126.782000 | 5 | 20 |
| 111 | Go | 154.448254 | 3 | 12 |
| 112 | Bun compiled | 168.513016 | 3 | 11 |
| 113 | Bun | 175.072610 | 3 | 10 |
| 114 | Deno | 177.753280 | 3 | 9 |
| 115 | Node | 255.440732 | 3 | 8 |
| 116 | PHP JIT | 1263.506579 | 3 | 15 |
| 117 | PHP | 3507.964607 | 3 | 14 |
| 118 | Ruby | 5504.774385 | 3 | 17 |
| 119 | Python | 6618.442306 | 3 | 16 |

History session: `bd8a5b7d689949a58a3f683391ef1c6b`. GPU screening time is excluded because it does not compute edit distances.
