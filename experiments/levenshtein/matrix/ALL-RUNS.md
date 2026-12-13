# Levenshtein · all runs

Intel(R) Core(TM) Ultra X9 388H · CPU 3 · 72 words · 2,556 pairs · checksum 554,324

25 main entries + 64 mask trials + 18 retests + 12 batch runs = **119 timed groups**. Times in ms. Lower is better.

## Main leaderboard

| Rank | Implementation | Median ms |
|---:|---|---:|
| 1 | Form Sys AVX2 Myers (Super Optimization) | 0.5043 |
| 2 | Form asm! AVX2 Myers (Super Optimization) | 0.5051 |
| 3 | Form x86! AVX2 Myers (Super Optimization) | 0.5060 |
| 4 | C++ AVX2 Myers | 1.1295 |
| 5 | LLVM IR | 1.4989 |
| 6 | Mk SIMD | 10.6373 |
| 7 | ObjC | 32.1801 |
| 8 | Mk scalar | 60.2484 |
| 9 | Rust | 60.5521 |
| 10 | C | 78.4228 |
| 11 | C++ scalar | 79.7747 |
| 12 | scalar x86-64 | 79.8211 |
| 13 | Swift | 82.0700 |
| 14 | Go | 100.6897 |
| 15 | Zig | 125.1130 |
| 16 | Form asm! | 126.8780 |
| 17 | Form Sys | 133.8400 |
| 18 | Bun compiled | 146.3495 |
| 19 | Bun | 162.9095 |
| 20 | Deno | 179.0924 |
| 21 | Node | 255.8723 |
| 22 | PHP JIT | 1104.9430 |
| 23 | PHP | 2500.7785 |
| 24 | Ruby | 4700.8208 |
| 25 | Python | 7014.9539 |
| — | Blood | no public compiler found |
| — | ASM AVX-512 | AVX-512F unavailable |

All three Form AVX2 rows use byte-identical Myers loops and the same batch planner. Each median covers 33 interleaved calls. The plain Sys and asm! rows are the original scalar dynamic programs.

Form x86!, C++ AVX2 and LLVM IR use Myers. The scalar and Mk SIMD entries use Wagner-Fischer. These are local implementations, not a reproduction of the chart.

## Form x86! · all 64 mask pairs (Super Optimization search)

Row = first mask, column = second mask. Each cell is a 51-call median with planned batches. (0, 0) is the original mask sequence, (0, 4) changes the second mask and (4, 4) changes both. The fastest sweep result is **not** an independent confirmation.

| First / second | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| 0 | 0.5729 | 0.5751 | 0.5710 | 0.5724 | 0.5439 | 0.5102 | 0.5727 | 0.5758 |
| 1 | 0.5732 | 0.6098 | 0.5721 | 0.5749 | 0.5441 | 0.5417 | 0.5729 | 0.5723 |
| 2 | 0.5729 | 0.5689 | 0.5736 | 0.5712 | 0.5415 | 0.5427 | 0.5722 | 0.5734 |
| 3 | 0.5724 | 0.6119 | 0.5371 | 0.5726 | 0.5807 | 0.5434 | 0.5739 | 0.6109 |
| 4 | 0.5376 | 0.5736 | 0.5391 | 0.5406 | 0.5363 | 0.5048 | 0.5393 | 0.5639 |
| 5 | 0.5394 | 0.5396 | 0.5462 | 0.5746 | 0.5387 | 0.5046 | 0.5374 | 0.5386 |
| 6 | 0.5716 | 0.5380 | 0.5732 | 0.5720 | 0.5671 | 0.5440 | 0.6112 | 0.5741 |
| 7 | 0.5732 | 0.6112 | 0.5801 | 0.5734 | 0.5405 | 0.5425 | 0.5387 | 0.5605 |

## Retests and batch runs

Each listed number is a separate 51-call median, in execution order within its row. Retests alternate the original, current and sweep winner. If the winner duplicates either, all repeats are retained. Batch runs use both optimized masks.

| Form x86! | Median of medians | Every run (ms) |
|---|---:|---|
| (0, 0) | 0.5736 | 0.5739, 0.5744, 0.5737, 0.5728, 0.5730, 0.5735 |
| (4, 4) | 0.5050 | 0.5046, 0.5050, 0.5054, 0.5049, 0.5045, 0.5054 |
| (5, 5) | 0.5052 | 0.5046, 0.5047, 0.5049, 0.5070, 0.5087, 0.5055 |
| fixed | 0.6655 | 0.6511, 0.6791, 0.6472, 0.6959, 0.6961, 0.6519 |
| planned | 0.5207 | 0.5339, 0.5078, 0.5347, 0.5335, 0.5041, 0.5042 |

## Combined ranking · every timed group

Repeats are measurements of the same kernel, not additional languages. Order is the timing group’s position in this session. CPU frequency and load can change between groups.

| Rank | Implementation / trial | Median ms | Calls | Order |
|---:|---|---:|---:|---:|
| 1 | Form x86! planned batches · run 5 (Super Optimization) | 0.504131 | 51 | 35 |
| 2 | Form x86! planned batches · run 6 (Super Optimization) | 0.504242 | 51 | 36 |
| 3 | Form Sys AVX2 Myers (Super Optimization) | 0.504261 | 33 | 23 |
| 4 | Form x86! (4, 4) · retest 5 | 0.504523 | 51 | 115 |
| 5 | Form x86! (4, 4) · retest 1 | 0.504583 | 51 | 103 |
| 6 | Form x86! (5, 5) · sweep | 0.504623 | 51 | 81 |
| 7 | Form x86! (5, 5) · retest 1 | 0.504630 | 51 | 104 |
| 8 | Form x86! (5, 5) · retest 2 | 0.504709 | 51 | 105 |
| 9 | Form x86! (4, 5) · sweep | 0.504818 | 51 | 55 |
| 10 | Form x86! (5, 5) · retest 3 | 0.504877 | 51 | 110 |
| 11 | Form x86! (4, 4) · retest 4 | 0.504915 | 51 | 112 |
| 12 | Form x86! (4, 4) · retest 2 | 0.505025 | 51 | 106 |
| 13 | Form asm! AVX2 Myers (Super Optimization) | 0.505073 | 33 | 24 |
| 14 | Form x86! (4, 4) · retest 6 | 0.505354 | 51 | 118 |
| 15 | Form x86! (4, 4) · retest 3 | 0.505436 | 51 | 109 |
| 16 | Form x86! (5, 5) · retest 6 | 0.505494 | 51 | 117 |
| 17 | Form x86! AVX2 Myers (Super Optimization) | 0.506000 | 33 | 25 |
| 18 | Form x86! (5, 5) · retest 4 | 0.506961 | 51 | 111 |
| 19 | Form x86! planned batches · run 2 (Super Optimization) | 0.507821 | 51 | 28 |
| 20 | Form x86! (5, 5) · retest 5 | 0.508671 | 51 | 116 |
| 21 | Form x86! (0, 5) · sweep | 0.510157 | 51 | 99 |
| 22 | Form x86! planned batches · run 4 (Super Optimization) | 0.533530 | 51 | 32 |
| 23 | Form x86! planned batches · run 1 (Super Optimization) | 0.533883 | 51 | 27 |
| 24 | Form x86! planned batches · run 3 (Super Optimization) | 0.534661 | 51 | 31 |
| 25 | Form x86! (4, 4) · sweep | 0.536269 | 51 | 66 |
| 26 | Form x86! (3, 2) · sweep | 0.537146 | 51 | 97 |
| 27 | Form x86! (5, 6) · sweep | 0.537368 | 51 | 58 |
| 28 | Form x86! (4, 0) · sweep | 0.537551 | 51 | 41 |
| 29 | Form x86! (6, 1) · sweep | 0.537977 | 51 | 98 |
| 30 | Form x86! (5, 7) · sweep | 0.538633 | 51 | 79 |
| 31 | Form x86! (5, 4) · sweep | 0.538687 | 51 | 63 |
| 32 | Form x86! (7, 6) · sweep | 0.538703 | 51 | 96 |
| 33 | Form x86! (4, 2) · sweep | 0.539095 | 51 | 90 |
| 34 | Form x86! (4, 6) · sweep | 0.539261 | 51 | 46 |
| 35 | Form x86! (5, 0) · sweep | 0.539405 | 51 | 73 |
| 36 | Form x86! (5, 1) · sweep | 0.539638 | 51 | 54 |
| 37 | Form x86! (7, 4) · sweep | 0.540475 | 51 | 83 |
| 38 | Form x86! (4, 3) · sweep | 0.540590 | 51 | 89 |
| 39 | Form x86! (2, 4) · sweep | 0.541462 | 51 | 72 |
| 40 | Form x86! (1, 5) · sweep | 0.541677 | 51 | 61 |
| 41 | Form x86! (7, 5) · sweep | 0.542476 | 51 | 76 |
| 42 | Form x86! (2, 5) · sweep | 0.542714 | 51 | 88 |
| 43 | Form x86! (3, 5) · sweep | 0.543396 | 51 | 57 |
| 44 | Form x86! (0, 4) · sweep | 0.543940 | 51 | 74 |
| 45 | Form x86! (6, 5) · sweep | 0.544023 | 51 | 94 |
| 46 | Form x86! (1, 4) · sweep | 0.544103 | 51 | 47 |
| 47 | Form x86! (5, 2) · sweep | 0.546173 | 51 | 59 |
| 48 | Form x86! (7, 7) · sweep | 0.560491 | 51 | 95 |
| 49 | Form x86! (4, 7) · sweep | 0.563864 | 51 | 42 |
| 50 | Form x86! (6, 4) · sweep | 0.567079 | 51 | 48 |
| 51 | Form x86! (2, 1) · sweep | 0.568919 | 51 | 100 |
| 52 | Form x86! (0, 2) · sweep | 0.570979 | 51 | 92 |
| 53 | Form x86! (2, 3) · sweep | 0.571248 | 51 | 53 |
| 54 | Form x86! (6, 0) · sweep | 0.571590 | 51 | 52 |
| 55 | Form x86! (6, 3) · sweep | 0.571971 | 51 | 82 |
| 56 | Form x86! (1, 2) · sweep | 0.572140 | 51 | 85 |
| 57 | Form x86! (2, 6) · sweep | 0.572219 | 51 | 39 |
| 58 | Form x86! (1, 7) · sweep | 0.572280 | 51 | 80 |
| 59 | Form x86! (0, 3) · sweep | 0.572385 | 51 | 86 |
| 60 | Form x86! (3, 0) · sweep | 0.572438 | 51 | 91 |
| 61 | Form x86! (3, 3) · sweep | 0.572641 | 51 | 77 |
| 62 | Form x86! (0, 6) · sweep | 0.572733 | 51 | 101 |
| 63 | Form x86! (0, 0) · retest 4 | 0.572785 | 51 | 113 |
| 64 | Form x86! (0, 0) · sweep | 0.572855 | 51 | 78 |
| 65 | Form x86! (2, 0) · sweep | 0.572880 | 51 | 49 |
| 66 | Form x86! (1, 6) · sweep | 0.572896 | 51 | 44 |
| 67 | Form x86! (0, 0) · retest 5 | 0.573045 | 51 | 114 |
| 68 | Form x86! (6, 2) · sweep | 0.573170 | 51 | 87 |
| 69 | Form x86! (7, 0) · sweep | 0.573178 | 51 | 75 |
| 70 | Form x86! (1, 0) · sweep | 0.573220 | 51 | 84 |
| 71 | Form x86! (7, 3) · sweep | 0.573361 | 51 | 45 |
| 72 | Form x86! (2, 7) · sweep | 0.573410 | 51 | 51 |
| 73 | Form x86! (0, 0) · retest 6 | 0.573524 | 51 | 119 |
| 74 | Form x86! (2, 2) · sweep | 0.573605 | 51 | 60 |
| 75 | Form x86! (4, 1) · sweep | 0.573646 | 51 | 65 |
| 76 | Form x86! (0, 0) · retest 3 | 0.573664 | 51 | 108 |
| 77 | Form x86! (3, 6) · sweep | 0.573864 | 51 | 40 |
| 78 | Form x86! (0, 0) · retest 1 | 0.573929 | 51 | 102 |
| 79 | Form x86! (6, 7) · sweep | 0.574053 | 51 | 93 |
| 80 | Form x86! (0, 0) · retest 2 | 0.574371 | 51 | 107 |
| 81 | Form x86! (5, 3) · sweep | 0.574567 | 51 | 67 |
| 82 | Form x86! (1, 3) · sweep | 0.574915 | 51 | 43 |
| 83 | Form x86! (0, 1) · sweep | 0.575055 | 51 | 56 |
| 84 | Form x86! (0, 7) · sweep | 0.575756 | 51 | 38 |
| 85 | Form x86! (7, 2) · sweep | 0.580083 | 51 | 50 |
| 86 | Form x86! (3, 4) · sweep | 0.580672 | 51 | 71 |
| 87 | Form x86! (1, 1) · sweep | 0.609797 | 51 | 62 |
| 88 | Form x86! (3, 7) · sweep | 0.610855 | 51 | 68 |
| 89 | Form x86! (6, 6) · sweep | 0.611205 | 51 | 69 |
| 90 | Form x86! (7, 1) · sweep | 0.611212 | 51 | 70 |
| 91 | Form x86! (3, 1) · sweep | 0.611915 | 51 | 64 |
| 92 | Form x86! fixed batches · run 3 (Super Optimization) | 0.647160 | 51 | 30 |
| 93 | Form x86! fixed batches · run 1 (Super Optimization) | 0.651051 | 51 | 26 |
| 94 | Form x86! fixed batches · run 6 (Super Optimization) | 0.651923 | 51 | 37 |
| 95 | Form x86! fixed batches · run 2 (Super Optimization) | 0.679130 | 51 | 29 |
| 96 | Form x86! fixed batches · run 4 (Super Optimization) | 0.695864 | 51 | 33 |
| 97 | Form x86! fixed batches · run 5 (Super Optimization) | 0.696121 | 51 | 34 |
| 98 | C++ AVX2 Myers | 1.129540 | 31 | 22 |
| 99 | LLVM IR | 1.498850 | 3 | 1 |
| 100 | Mk SIMD | 10.637338 | 3 | 3 |
| 101 | ObjC | 32.180116 | 3 | 13 |
| 102 | Mk scalar | 60.248430 | 3 | 2 |
| 103 | Rust | 60.552118 | 3 | 5 |
| 104 | C | 78.422816 | 3 | 4 |
| 105 | C++ scalar | 79.774700 | 5 | 18 |
| 106 | scalar x86-64 | 79.821100 | 5 | 19 |
| 107 | Swift | 82.069980 | 3 | 6 |
| 108 | Go | 100.689661 | 3 | 12 |
| 109 | Zig | 125.112982 | 3 | 7 |
| 110 | Form asm! | 126.878000 | 5 | 21 |
| 111 | Form Sys | 133.840000 | 5 | 20 |
| 112 | Bun compiled | 146.349506 | 3 | 11 |
| 113 | Bun | 162.909487 | 3 | 10 |
| 114 | Deno | 179.092361 | 3 | 9 |
| 115 | Node | 255.872312 | 3 | 8 |
| 116 | PHP JIT | 1104.942955 | 3 | 15 |
| 117 | PHP | 2500.778550 | 3 | 14 |
| 118 | Ruby | 4700.820812 | 3 | 17 |
| 119 | Python | 7014.953865 | 3 | 16 |

History session: `a672726baafb4ffba35c46b326aa35fc`. GPU screening time is excluded because it does not compute edit distances.
