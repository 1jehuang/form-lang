# Levenshtein · all runs

Intel(R) Core(TM) Ultra X9 388H · CPU 3 · 72 words · 2,556 pairs · checksum 554,324

26 main entries + 64 mask trials + 18 retests + 12 batch runs = **120 timed groups**. Times in ms. Lower is better.

## Main leaderboard

| Rank | Implementation | Median ms |
|---:|---|---:|
| 1 | Form x86! AVX2 Myers (Super Optimization) | 0.4417 |
| 2 | Form Sys AVX2 Myers (Super Optimization) | 0.4423 |
| 3 | Rust AVX2 Myers | 0.4432 |
| 4 | Form asm! AVX2 Myers (Super Optimization) | 0.4438 |
| 5 | C++ AVX2 Myers | 1.1996 |
| 6 | Zig AVX2 Myers | 1.5310 |
| 7 | LLVM IR | 1.8985 |
| 8 | Mk SIMD | 12.7206 |
| 9 | ObjC | 43.4211 |
| 10 | Mk scalar | 76.7613 |
| 11 | C | 100.2039 |
| 12 | Swift | 102.0517 |
| 13 | Go | 130.4250 |
| 14 | Zig | 176.7508 |
| 15 | C++ scalar | 177.7330 |
| 16 | scalar x86-64 | 185.9420 |
| 17 | Bun compiled | 206.7325 |
| 18 | Deno | 210.1624 |
| 19 | Bun | 215.1460 |
| 20 | Form asm! | 275.3080 |
| 21 | Form Sys | 320.3720 |
| 22 | Node | 327.2888 |
| 23 | PHP JIT | 1389.6035 |
| 24 | PHP | 3753.7548 |
| 25 | Ruby | 5021.1153 |
| 26 | Python | 8280.8926 |
| — | Blood | no public compiler found |
| — | ASM AVX-512 | AVX-512F unavailable |

All three Form AVX2 rows use byte-identical Myers loops and the same batch planner. Each median covers 33 interleaved calls. The plain Sys and asm! rows are the original scalar dynamic programs.

The three Form AVX2 rows, mask trials and batch controls include a shared C++ repeated-byte shortcut. It resolves 1,521 of 2,556 pairs by counting bytes. The remaining 1,035 pairs use Form Myers. All preprocessing and result assembly are timed.

Rust AVX2 Myers is a standalone Rust implementation. It times the repeated-byte shortcut, adaptive lane planning, profiles, SIMD sweeps and result assembly. Each of 33 measured outputs is checked pairwise against scalar DP.

Zig AVX2 Myers uses a Zig four-lane kernel with the same C++ driver and pairwise checks as LLVM IR. Zig without AVX2 in the label is the separate scalar DP baseline.

Form x86!, C++ AVX2 and LLVM IR use Myers. The scalar and Mk SIMD entries use Wagner-Fischer. These are local implementations, not a reproduction of the chart.

## Form x86! · all 64 mask pairs (Super Optimization search)

Row = first mask, column = second mask. Each cell is a 51-call median with planned batches. (0, 0) is the original mask sequence, (0, 4) changes the second mask and (4, 4) changes both. The fastest sweep result is **not** an independent confirmation.

| First / second | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| 0 | 0.5646 | 0.5262 | 0.6144 | 0.5656 | 0.5063 | 0.5907 | 0.6135 | 0.4744 |
| 1 | 0.5671 | 0.5249 | 0.5665 | 0.4744 | 0.5068 | 0.5054 | 0.4753 | 0.5257 |
| 2 | 0.5260 | 0.6132 | 0.5260 | 0.5260 | 0.5062 | 0.5441 | 0.4747 | 0.5259 |
| 3 | 0.6111 | 0.5263 | 0.6189 | 0.5264 | 0.5072 | 0.5049 | 0.4748 | 0.5253 |
| 4 | 0.4539 | 0.5025 | 0.5399 | 0.5402 | 0.4862 | 0.4849 | 0.5014 | 0.4536 |
| 5 | 0.5027 | 0.5022 | 0.5016 | 0.5033 | 0.4865 | 0.4872 | 0.5020 | 0.5019 |
| 6 | 0.5260 | 0.6140 | 0.5659 | 0.5658 | 0.5056 | 0.5924 | 0.5257 | 0.6138 |
| 7 | 0.5255 | 0.5249 | 0.5254 | 0.4744 | 0.5472 | 0.5046 | 0.6143 | 0.6134 |

## Retests and batch runs

Each listed number is a separate 51-call median, in execution order within its row. Retests alternate the original, current and sweep winner. If the winner duplicates either, all repeats are retained. Batch runs use both optimized masks.

| Form x86! | Median of medians | Every run (ms) |
|---|---:|---|
| (0, 0) | 0.6274 | 0.6143, 0.6139, 0.6146, 0.6403, 0.6462, 0.6453 |
| (4, 4) | 0.5781 | 0.5668, 0.5666, 0.5663, 0.5895, 0.5926, 0.5911 |
| (4, 7) | 0.5865 | 0.5850, 0.5860, 0.5866, 0.5864, 0.6126, 0.6110 |
| fixed | 0.5426 | 0.5425, 0.5442, 0.5427, 0.5458, 0.5421, 0.5421 |
| planned | 0.4394 | 0.4399, 0.4386, 0.4388, 0.4404, 0.4393, 0.4394 |

## Combined ranking · every timed group

Repeats are measurements of the same kernel, not additional languages. Order is the timing group’s position in this session. CPU frequency and load can change between groups.

| Rank | Implementation / trial | Median ms | Calls | Order |
|---:|---|---:|---:|---:|
| 1 | Form x86! planned batches · run 2 (Super Optimization) | 0.438584 | 51 | 29 |
| 2 | Form x86! planned batches · run 3 (Super Optimization) | 0.438765 | 51 | 32 |
| 3 | Form x86! planned batches · run 5 (Super Optimization) | 0.439330 | 51 | 36 |
| 4 | Form x86! planned batches · run 6 (Super Optimization) | 0.439445 | 51 | 37 |
| 5 | Form x86! planned batches · run 1 (Super Optimization) | 0.439917 | 51 | 28 |
| 6 | Form x86! planned batches · run 4 (Super Optimization) | 0.440422 | 51 | 33 |
| 7 | Form x86! AVX2 Myers (Super Optimization) | 0.441735 | 33 | 26 |
| 8 | Form Sys AVX2 Myers (Super Optimization) | 0.442287 | 33 | 24 |
| 9 | Rust AVX2 Myers | 0.443225 | 33 | 18 |
| 10 | Form asm! AVX2 Myers (Super Optimization) | 0.443771 | 33 | 25 |
| 11 | Form x86! (4, 7) · sweep | 0.453568 | 51 | 43 |
| 12 | Form x86! (4, 0) · sweep | 0.453923 | 51 | 42 |
| 13 | Form x86! (0, 7) · sweep | 0.474410 | 51 | 39 |
| 14 | Form x86! (7, 3) · sweep | 0.474423 | 51 | 46 |
| 15 | Form x86! (1, 3) · sweep | 0.474449 | 51 | 44 |
| 16 | Form x86! (2, 6) · sweep | 0.474660 | 51 | 40 |
| 17 | Form x86! (3, 6) · sweep | 0.474826 | 51 | 41 |
| 18 | Form x86! (1, 6) · sweep | 0.475335 | 51 | 45 |
| 19 | Form x86! (4, 5) · sweep | 0.484942 | 51 | 56 |
| 20 | Form x86! (4, 4) · sweep | 0.486219 | 51 | 67 |
| 21 | Form x86! (5, 4) · sweep | 0.486451 | 51 | 64 |
| 22 | Form x86! (5, 5) · sweep | 0.487214 | 51 | 82 |
| 23 | Form x86! (4, 6) · sweep | 0.501389 | 51 | 47 |
| 24 | Form x86! (5, 2) · sweep | 0.501618 | 51 | 60 |
| 25 | Form x86! (5, 7) · sweep | 0.501866 | 51 | 80 |
| 26 | Form x86! (5, 6) · sweep | 0.502036 | 51 | 59 |
| 27 | Form x86! (5, 1) · sweep | 0.502241 | 51 | 55 |
| 28 | Form x86! (4, 1) · sweep | 0.502468 | 51 | 66 |
| 29 | Form x86! (5, 0) · sweep | 0.502719 | 51 | 74 |
| 30 | Form x86! (5, 3) · sweep | 0.503275 | 51 | 68 |
| 31 | Form x86! (7, 5) · sweep | 0.504572 | 51 | 77 |
| 32 | Form x86! (3, 5) · sweep | 0.504905 | 51 | 58 |
| 33 | Form x86! (1, 5) · sweep | 0.505359 | 51 | 62 |
| 34 | Form x86! (6, 4) · sweep | 0.505620 | 51 | 49 |
| 35 | Form x86! (2, 4) · sweep | 0.506159 | 51 | 73 |
| 36 | Form x86! (0, 4) · sweep | 0.506268 | 51 | 75 |
| 37 | Form x86! (1, 4) · sweep | 0.506763 | 51 | 48 |
| 38 | Form x86! (3, 4) · sweep | 0.507186 | 51 | 72 |
| 39 | Form x86! (1, 1) · sweep | 0.524888 | 51 | 63 |
| 40 | Form x86! (7, 1) · sweep | 0.524940 | 51 | 71 |
| 41 | Form x86! (3, 7) · sweep | 0.525349 | 51 | 69 |
| 42 | Form x86! (7, 2) · sweep | 0.525447 | 51 | 51 |
| 43 | Form x86! (7, 0) · sweep | 0.525469 | 51 | 76 |
| 44 | Form x86! (6, 6) · sweep | 0.525669 | 51 | 70 |
| 45 | Form x86! (1, 7) · sweep | 0.525693 | 51 | 81 |
| 46 | Form x86! (2, 7) · sweep | 0.525921 | 51 | 52 |
| 47 | Form x86! (6, 0) · sweep | 0.525953 | 51 | 53 |
| 48 | Form x86! (2, 3) · sweep | 0.525967 | 51 | 54 |
| 49 | Form x86! (2, 0) · sweep | 0.526036 | 51 | 50 |
| 50 | Form x86! (2, 2) · sweep | 0.526044 | 51 | 61 |
| 51 | Form x86! (0, 1) · sweep | 0.526211 | 51 | 57 |
| 52 | Form x86! (3, 1) · sweep | 0.526313 | 51 | 65 |
| 53 | Form x86! (3, 3) · sweep | 0.526371 | 51 | 78 |
| 54 | Form x86! (4, 2) · sweep | 0.539933 | 51 | 91 |
| 55 | Form x86! (4, 3) · sweep | 0.540217 | 51 | 90 |
| 56 | Form x86! fixed batches · run 6 (Super Optimization) | 0.542112 | 51 | 38 |
| 57 | Form x86! fixed batches · run 5 (Super Optimization) | 0.542134 | 51 | 35 |
| 58 | Form x86! fixed batches · run 1 (Super Optimization) | 0.542545 | 51 | 27 |
| 59 | Form x86! fixed batches · run 3 (Super Optimization) | 0.542729 | 51 | 31 |
| 60 | Form x86! (2, 5) · sweep | 0.544074 | 51 | 89 |
| 61 | Form x86! fixed batches · run 2 (Super Optimization) | 0.544197 | 51 | 30 |
| 62 | Form x86! fixed batches · run 4 (Super Optimization) | 0.545817 | 51 | 34 |
| 63 | Form x86! (7, 4) · sweep | 0.547228 | 51 | 84 |
| 64 | Form x86! (0, 0) · sweep | 0.564642 | 51 | 79 |
| 65 | Form x86! (0, 3) · sweep | 0.565554 | 51 | 87 |
| 66 | Form x86! (6, 3) · sweep | 0.565796 | 51 | 83 |
| 67 | Form x86! (6, 2) · sweep | 0.565915 | 51 | 88 |
| 68 | Form x86! (4, 4) · retest 3 | 0.566258 | 51 | 110 |
| 69 | Form x86! (1, 2) · sweep | 0.566509 | 51 | 86 |
| 70 | Form x86! (4, 4) · retest 2 | 0.566603 | 51 | 107 |
| 71 | Form x86! (4, 4) · retest 1 | 0.566813 | 51 | 104 |
| 72 | Form x86! (1, 0) · sweep | 0.567091 | 51 | 85 |
| 73 | Form x86! (4, 7) · retest 1 | 0.584974 | 51 | 105 |
| 74 | Form x86! (4, 7) · retest 2 | 0.586025 | 51 | 106 |
| 75 | Form x86! (4, 7) · retest 4 | 0.586422 | 51 | 112 |
| 76 | Form x86! (4, 7) · retest 3 | 0.586568 | 51 | 111 |
| 77 | Form x86! (4, 4) · retest 4 | 0.589453 | 51 | 113 |
| 78 | Form x86! (0, 5) · sweep | 0.590651 | 51 | 100 |
| 79 | Form x86! (4, 4) · retest 6 | 0.591092 | 51 | 119 |
| 80 | Form x86! (6, 5) · sweep | 0.592436 | 51 | 95 |
| 81 | Form x86! (4, 4) · retest 5 | 0.592567 | 51 | 116 |
| 82 | Form x86! (4, 7) · retest 6 | 0.611050 | 51 | 118 |
| 83 | Form x86! (3, 0) · sweep | 0.611068 | 51 | 92 |
| 84 | Form x86! (4, 7) · retest 5 | 0.612571 | 51 | 117 |
| 85 | Form x86! (2, 1) · sweep | 0.613209 | 51 | 101 |
| 86 | Form x86! (7, 7) · sweep | 0.613356 | 51 | 96 |
| 87 | Form x86! (0, 6) · sweep | 0.613531 | 51 | 102 |
| 88 | Form x86! (6, 7) · sweep | 0.613762 | 51 | 94 |
| 89 | Form x86! (0, 0) · retest 2 | 0.613884 | 51 | 108 |
| 90 | Form x86! (6, 1) · sweep | 0.613952 | 51 | 99 |
| 91 | Form x86! (0, 0) · retest 1 | 0.614265 | 51 | 103 |
| 92 | Form x86! (7, 6) · sweep | 0.614286 | 51 | 97 |
| 93 | Form x86! (0, 2) · sweep | 0.614408 | 51 | 93 |
| 94 | Form x86! (0, 0) · retest 3 | 0.614618 | 51 | 109 |
| 95 | Form x86! (3, 2) · sweep | 0.618948 | 51 | 98 |
| 96 | Form x86! (0, 0) · retest 4 | 0.640280 | 51 | 114 |
| 97 | Form x86! (0, 0) · retest 6 | 0.645338 | 51 | 120 |
| 98 | Form x86! (0, 0) · retest 5 | 0.646175 | 51 | 115 |
| 99 | C++ AVX2 Myers | 1.199580 | 31 | 23 |
| 100 | Zig AVX2 Myers | 1.531000 | 3 | 1 |
| 101 | LLVM IR | 1.898480 | 3 | 2 |
| 102 | Mk SIMD | 12.720590 | 3 | 4 |
| 103 | ObjC | 43.421065 | 3 | 13 |
| 104 | Mk scalar | 76.761328 | 3 | 3 |
| 105 | C | 100.203948 | 3 | 5 |
| 106 | Swift | 102.051662 | 3 | 6 |
| 107 | Go | 130.425032 | 3 | 12 |
| 108 | Zig | 176.750791 | 3 | 7 |
| 109 | C++ scalar | 177.733000 | 5 | 19 |
| 110 | scalar x86-64 | 185.942000 | 5 | 20 |
| 111 | Bun compiled | 206.732482 | 3 | 11 |
| 112 | Deno | 210.162433 | 3 | 9 |
| 113 | Bun | 215.146019 | 3 | 10 |
| 114 | Form asm! | 275.308000 | 5 | 22 |
| 115 | Form Sys | 320.372000 | 5 | 21 |
| 116 | Node | 327.288768 | 3 | 8 |
| 117 | PHP JIT | 1389.603500 | 3 | 15 |
| 118 | PHP | 3753.754760 | 3 | 14 |
| 119 | Ruby | 5021.115251 | 3 | 17 |
| 120 | Python | 8280.892565 | 3 | 16 |

History session: `6d12c64e2e804e6a9da9491724e7e1e9`. GPU screening time is excluded because it does not compute edit distances.
