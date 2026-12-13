# Levenshtein · all runs

Intel(R) Core(TM) Ultra X9 388H · CPU 3 · 72 words · 2,556 pairs · checksum 554,324

23 main entries + 64 mask trials + 18 retests + 12 batch runs = **117 timed groups**. Times in ms. Lower is better.

## Main leaderboard

| Rank | Implementation | Median ms |
|---:|---|---:|
| 1 | Form x86! AVX2 Myers | 0.7477 |
| 2 | C++ AVX2 Myers | 1.2136 |
| 3 | LLVM IR | 1.8838 |
| 4 | Mk SIMD | 15.7813 |
| 5 | ObjC | 33.5528 |
| 6 | scalar x86-64 | 69.8675 |
| 7 | C++ scalar | 70.0646 |
| 8 | Rust | 76.1044 |
| 9 | Swift | 89.2254 |
| 10 | Mk scalar | 99.8346 |
| 11 | Go | 108.8154 |
| 12 | Zig | 112.8316 |
| 13 | C | 117.3206 |
| 14 | Form asm! | 139.9940 |
| 15 | Form Sys | 140.3260 |
| 16 | Bun compiled | 162.0255 |
| 17 | Bun | 163.1301 |
| 18 | Deno | 166.2071 |
| 19 | Node | 228.0221 |
| 20 | PHP JIT | 1321.5696 |
| 21 | PHP | 3087.1603 |
| 22 | Ruby | 4675.4215 |
| 23 | Python | 7308.9402 |
| — | Blood | no public compiler found |
| — | ASM AVX-512 | AVX-512F unavailable |

Form x86!, C++ AVX2 and LLVM IR use Myers. The scalar and Mk SIMD entries use Wagner-Fischer. These are local implementations, not a reproduction of the chart.

## Form x86! · all 64 mask pairs

Row = first mask, column = second mask. Each cell is a 51-call median with planned batches. (0, 0) is the original mask sequence, (0, 4) changes the second mask and (4, 4) changes both. The fastest sweep result is **not** an independent confirmation.

| First / second | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| 0 | 0.8414 | 0.7834 | 0.8376 | 0.8481 | 0.9507 | 0.8073 | 0.7859 | 0.7396 |
| 1 | 0.8503 | 0.7370 | 0.7888 | 0.7413 | 0.7373 | 0.6848 | 0.7406 | 0.9285 |
| 2 | 0.7858 | 0.9260 | 0.7393 | 0.7857 | 0.9447 | 0.7868 | 0.7401 | 0.7866 |
| 3 | 0.8524 | 0.7221 | 0.8405 | 0.9366 | 1.0670 | 0.7878 | 0.7420 | 1.8452 |
| 4 | 0.6966 | 0.6983 | 0.7877 | 0.7851 | 0.6597 | 0.6977 | 0.7880 | 0.6956 |
| 5 | 0.9387 | 0.7435 | 0.7381 | 1.0957 | 0.6610 | 0.7470 | 0.7887 | 0.8508 |
| 6 | 0.7819 | 0.9792 | 0.8457 | 0.8384 | 0.7399 | 0.7902 | 1.5813 | 0.8505 |
| 7 | 0.9381 | 1.3940 | 0.7839 | 0.9275 | 0.8755 | 0.8666 | 0.8599 | 0.8389 |

## Retests and batch runs

Each listed number is a separate 51-call median, in execution order within its row. Retests alternate the original, current and sweep winner. If the winner duplicates either, all repeats are retained. Batch runs use both optimized masks.

| Form x86! | Median of medians | Every run (ms) |
|---|---:|---|
| (0, 0) | 0.8453 | 0.8364, 0.9277, 0.8437, 0.9298, 0.8468, 0.8366 |
| (4, 4) | 0.7478 | 0.7013, 0.7484, 0.7481, 0.7458, 0.8272, 0.8239, 0.8247, 0.8271, 0.7438, 0.7427, 0.7438, 0.7474 |
| fixed | 0.7739 | 0.7733, 0.7744, 0.7740, 0.7760, 0.7736, 0.7739 |
| planned | 0.6627 | 0.6633, 0.6612, 0.6617, 0.6622, 0.6634, 0.6639 |

## Combined ranking · every timed group

Repeats are measurements of the same kernel, not additional languages. Order is the timing group’s position in this session. CPU frequency and load can change between groups.

| Rank | Implementation / trial | Median ms | Calls | Order |
|---:|---|---:|---:|---:|
| 1 | Form x86! (4, 4) · sweep | 0.659740 | 51 | 64 |
| 2 | Form x86! (5, 4) · sweep | 0.661032 | 51 | 61 |
| 3 | Form x86! planned batches · run 2 | 0.661245 | 51 | 26 |
| 4 | Form x86! planned batches · run 3 | 0.661718 | 51 | 29 |
| 5 | Form x86! planned batches · run 4 | 0.662177 | 51 | 30 |
| 6 | Form x86! planned batches · run 1 | 0.663266 | 51 | 25 |
| 7 | Form x86! planned batches · run 5 | 0.663418 | 51 | 33 |
| 8 | Form x86! planned batches · run 6 | 0.663888 | 51 | 34 |
| 9 | Form x86! (1, 5) · sweep | 0.684782 | 51 | 59 |
| 10 | Form x86! (4, 7) · sweep | 0.695650 | 51 | 40 |
| 11 | Form x86! (4, 0) · sweep | 0.696586 | 51 | 39 |
| 12 | Form x86! (4, 5) · sweep | 0.697716 | 51 | 53 |
| 13 | Form x86! (4, 1) · sweep | 0.698282 | 51 | 63 |
| 14 | Form x86! (4, 4) · retest 1 | 0.701291 | 51 | 101 |
| 15 | Form x86! (3, 1) · sweep | 0.722103 | 51 | 62 |
| 16 | Form x86! (1, 1) · sweep | 0.737048 | 51 | 60 |
| 17 | Form x86! (1, 4) · sweep | 0.737298 | 51 | 45 |
| 18 | Form x86! (5, 2) · sweep | 0.738099 | 51 | 57 |
| 19 | Form x86! (2, 2) · sweep | 0.739264 | 51 | 58 |
| 20 | Form x86! (0, 7) · sweep | 0.739578 | 51 | 36 |
| 21 | Form x86! (6, 4) · sweep | 0.739938 | 51 | 46 |
| 22 | Form x86! (2, 6) · sweep | 0.740107 | 51 | 37 |
| 23 | Form x86! (1, 6) · sweep | 0.740555 | 51 | 42 |
| 24 | Form x86! (1, 3) · sweep | 0.741303 | 51 | 41 |
| 25 | Form x86! (3, 6) · sweep | 0.741959 | 51 | 38 |
| 26 | Form x86! (4, 4) · retest 10 | 0.742662 | 51 | 114 |
| 27 | Form x86! (5, 1) · sweep | 0.743533 | 51 | 52 |
| 28 | Form x86! (4, 4) · retest 9 | 0.743766 | 51 | 113 |
| 29 | Form x86! (4, 4) · retest 11 | 0.743815 | 51 | 115 |
| 30 | Form x86! (4, 4) · retest 4 | 0.745794 | 51 | 104 |
| 31 | Form x86! (5, 5) · sweep | 0.747048 | 51 | 79 |
| 32 | Form x86! (4, 4) · retest 12 | 0.747387 | 51 | 116 |
| 33 | Form x86! AVX2 Myers | 0.747729 | 31 | 23 |
| 34 | Form x86! (4, 4) · retest 3 | 0.748135 | 51 | 103 |
| 35 | Form x86! (4, 4) · retest 2 | 0.748413 | 51 | 102 |
| 36 | Form x86! fixed batches · run 1 | 0.773344 | 51 | 24 |
| 37 | Form x86! fixed batches · run 5 | 0.773643 | 51 | 32 |
| 38 | Form x86! fixed batches · run 6 | 0.773914 | 51 | 35 |
| 39 | Form x86! fixed batches · run 3 | 0.773974 | 51 | 28 |
| 40 | Form x86! fixed batches · run 2 | 0.774449 | 51 | 27 |
| 41 | Form x86! fixed batches · run 4 | 0.775976 | 51 | 31 |
| 42 | Form x86! (6, 0) · sweep | 0.781884 | 51 | 50 |
| 43 | Form x86! (0, 1) · sweep | 0.783447 | 51 | 54 |
| 44 | Form x86! (7, 2) · sweep | 0.783859 | 51 | 48 |
| 45 | Form x86! (4, 3) · sweep | 0.785062 | 51 | 87 |
| 46 | Form x86! (2, 3) · sweep | 0.785744 | 51 | 51 |
| 47 | Form x86! (2, 0) · sweep | 0.785790 | 51 | 47 |
| 48 | Form x86! (0, 6) · sweep | 0.785935 | 51 | 99 |
| 49 | Form x86! (2, 7) · sweep | 0.786563 | 51 | 49 |
| 50 | Form x86! (2, 5) · sweep | 0.786848 | 51 | 86 |
| 51 | Form x86! (4, 2) · sweep | 0.787661 | 51 | 88 |
| 52 | Form x86! (3, 5) · sweep | 0.787788 | 51 | 55 |
| 53 | Form x86! (4, 6) · sweep | 0.788035 | 51 | 44 |
| 54 | Form x86! (5, 6) · sweep | 0.788685 | 51 | 56 |
| 55 | Form x86! (1, 2) · sweep | 0.788767 | 51 | 83 |
| 56 | Form x86! (6, 5) · sweep | 0.790171 | 51 | 92 |
| 57 | Form x86! (0, 5) · sweep | 0.807268 | 51 | 97 |
| 58 | Form x86! (4, 4) · retest 6 | 0.823915 | 51 | 108 |
| 59 | Form x86! (4, 4) · retest 7 | 0.824663 | 51 | 109 |
| 60 | Form x86! (4, 4) · retest 8 | 0.827082 | 51 | 110 |
| 61 | Form x86! (4, 4) · retest 5 | 0.827156 | 51 | 107 |
| 62 | Form x86! (0, 0) · retest 1 | 0.836417 | 51 | 100 |
| 63 | Form x86! (0, 0) · retest 6 | 0.836617 | 51 | 117 |
| 64 | Form x86! (0, 2) · sweep | 0.837560 | 51 | 90 |
| 65 | Form x86! (6, 3) · sweep | 0.838444 | 51 | 80 |
| 66 | Form x86! (7, 7) · sweep | 0.838893 | 51 | 93 |
| 67 | Form x86! (3, 2) · sweep | 0.840494 | 51 | 95 |
| 68 | Form x86! (0, 0) · sweep | 0.841410 | 51 | 76 |
| 69 | Form x86! (0, 0) · retest 3 | 0.843742 | 51 | 106 |
| 70 | Form x86! (6, 2) · sweep | 0.845698 | 51 | 85 |
| 71 | Form x86! (0, 0) · retest 5 | 0.846830 | 51 | 112 |
| 72 | Form x86! (0, 3) · sweep | 0.848148 | 51 | 84 |
| 73 | Form x86! (1, 0) · sweep | 0.850336 | 51 | 82 |
| 74 | Form x86! (6, 7) · sweep | 0.850479 | 51 | 91 |
| 75 | Form x86! (5, 7) · sweep | 0.850832 | 51 | 77 |
| 76 | Form x86! (3, 0) · sweep | 0.852383 | 51 | 89 |
| 77 | Form x86! (7, 6) · sweep | 0.859947 | 51 | 94 |
| 78 | Form x86! (7, 5) · sweep | 0.866611 | 51 | 74 |
| 79 | Form x86! (7, 4) · sweep | 0.875472 | 51 | 81 |
| 80 | Form x86! (2, 1) · sweep | 0.925963 | 51 | 98 |
| 81 | Form x86! (7, 3) · sweep | 0.927515 | 51 | 43 |
| 82 | Form x86! (0, 0) · retest 2 | 0.927669 | 51 | 105 |
| 83 | Form x86! (1, 7) · sweep | 0.928451 | 51 | 78 |
| 84 | Form x86! (0, 0) · retest 4 | 0.929837 | 51 | 111 |
| 85 | Form x86! (3, 3) · sweep | 0.936596 | 51 | 75 |
| 86 | Form x86! (7, 0) · sweep | 0.938068 | 51 | 73 |
| 87 | Form x86! (5, 0) · sweep | 0.938731 | 51 | 71 |
| 88 | Form x86! (2, 4) · sweep | 0.944671 | 51 | 70 |
| 89 | Form x86! (0, 4) · sweep | 0.950714 | 51 | 72 |
| 90 | Form x86! (6, 1) · sweep | 0.979210 | 51 | 96 |
| 91 | Form x86! (3, 4) · sweep | 1.067040 | 51 | 69 |
| 92 | Form x86! (5, 3) · sweep | 1.095690 | 51 | 65 |
| 93 | C++ AVX2 Myers | 1.213560 | 31 | 22 |
| 94 | Form x86! (7, 1) · sweep | 1.394040 | 51 | 68 |
| 95 | Form x86! (6, 6) · sweep | 1.581280 | 51 | 67 |
| 96 | Form x86! (3, 7) · sweep | 1.845160 | 51 | 66 |
| 97 | LLVM IR | 1.883760 | 3 | 1 |
| 98 | Mk SIMD | 15.781322 | 3 | 3 |
| 99 | ObjC | 33.552801 | 3 | 13 |
| 100 | scalar x86-64 | 69.867500 | 5 | 19 |
| 101 | C++ scalar | 70.064600 | 5 | 18 |
| 102 | Rust | 76.104416 | 3 | 5 |
| 103 | Swift | 89.225442 | 3 | 6 |
| 104 | Mk scalar | 99.834578 | 3 | 2 |
| 105 | Go | 108.815443 | 3 | 12 |
| 106 | Zig | 112.831628 | 3 | 7 |
| 107 | C | 117.320577 | 3 | 4 |
| 108 | Form asm! | 139.994000 | 5 | 21 |
| 109 | Form Sys | 140.326000 | 5 | 20 |
| 110 | Bun compiled | 162.025486 | 3 | 11 |
| 111 | Bun | 163.130147 | 3 | 10 |
| 112 | Deno | 166.207087 | 3 | 9 |
| 113 | Node | 228.022135 | 3 | 8 |
| 114 | PHP JIT | 1321.569631 | 3 | 15 |
| 115 | PHP | 3087.160279 | 3 | 14 |
| 116 | Ruby | 4675.421484 | 3 | 17 |
| 117 | Python | 7308.940192 | 3 | 16 |

History session: `f5119d5df1534182a3dd60c06c12945c`. GPU screening time is excluded because it does not compute edit distances.
