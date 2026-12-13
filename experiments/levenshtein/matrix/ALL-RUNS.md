# Levenshtein · all runs

Intel(R) Core(TM) Ultra X9 388H · CPU 3 · 72 words · 2,556 pairs · checksum 554,324

25 main entries + 64 mask trials + 18 retests + 12 batch runs = **119 timed groups**. Times in ms. Lower is better.

## Main leaderboard

| Rank | Implementation | Median ms |
|---:|---|---:|
| 1 | Form asm! AVX2 Myers (Super Optimization) | 0.5228 |
| 2 | Form x86! AVX2 Myers (Super Optimization) | 0.5232 |
| 3 | Form Sys AVX2 Myers (Super Optimization) | 0.5238 |
| 4 | LLVM IR | 1.3517 |
| 5 | C++ AVX2 Myers | 1.4534 |
| 6 | Mk SIMD | 9.3957 |
| 7 | ObjC | 31.5701 |
| 8 | Rust | 49.6310 |
| 9 | Mk scalar | 56.1813 |
| 10 | Swift | 60.4095 |
| 11 | C | 66.9542 |
| 12 | C++ scalar | 79.6421 |
| 13 | scalar x86-64 | 89.3989 |
| 14 | Zig | 100.4419 |
| 15 | Go | 101.3648 |
| 16 | Deno | 141.3019 |
| 17 | Bun | 144.7862 |
| 18 | Form Sys | 151.0010 |
| 19 | Form asm! | 158.8180 |
| 20 | Bun compiled | 161.8353 |
| 21 | Node | 216.8690 |
| 22 | PHP JIT | 1249.3267 |
| 23 | PHP | 2307.9936 |
| 24 | Ruby | 5543.0172 |
| 25 | Python | 8206.3845 |
| — | Blood | no public compiler found |
| — | ASM AVX-512 | AVX-512F unavailable |

All three Form AVX2 rows use byte-identical Myers loops and the same batch planner. Each median covers 33 interleaved calls. The plain Sys and asm! rows are the original scalar dynamic programs.

The three Form AVX2 rows, mask trials and batch controls include a shared C++ repeated-byte shortcut. It resolves 1,521 of 2,556 pairs by counting bytes. The remaining 1,035 pairs use Form Myers. All preprocessing and result assembly are timed.

Form x86!, C++ AVX2 and LLVM IR use Myers. The scalar and Mk SIMD entries use Wagner-Fischer. These are local implementations, not a reproduction of the chart.

## Form x86! · all 64 mask pairs (Super Optimization search)

Row = first mask, column = second mask. Each cell is a 51-call median with planned batches. (0, 0) is the original mask sequence, (0, 4) changes the second mask and (4, 4) changes both. The fastest sweep result is **not** an independent confirmation.

| First / second | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| 0 | 0.5659 | 0.5256 | 0.4800 | 0.5252 | 0.5069 | 0.5060 | 0.5274 | 0.4750 |
| 1 | 0.5252 | 0.5252 | 0.5259 | 0.4743 | 0.4568 | 0.5061 | 0.4745 | 0.5251 |
| 2 | 0.4754 | 0.5255 | 0.5283 | 0.4748 | 0.5451 | 0.4733 | 0.4751 | 0.4750 |
| 3 | 0.5250 | 0.5293 | 0.5257 | 0.5669 | 0.5446 | 0.5068 | 0.4751 | 0.5663 |
| 4 | 0.4544 | 0.5393 | 0.4584 | 0.4591 | 0.5224 | 0.4866 | 0.4531 | 0.4536 |
| 5 | 0.5383 | 0.4538 | 0.5019 | 0.5410 | 0.4856 | 0.4855 | 0.5015 | 0.5012 |
| 6 | 0.4756 | 0.5264 | 0.4883 | 0.5250 | 0.4567 | 0.5023 | 0.5662 | 0.5217 |
| 7 | 0.5670 | 0.5660 | 0.4747 | 0.4742 | 0.5054 | 0.5439 | 0.5272 | 0.5248 |

## Retests and batch runs

Each listed number is a separate 51-call median, in execution order within its row. Retests alternate the original, current and sweep winner. If the winner duplicates either, all repeats are retained. Batch runs use both optimized masks.

| Form x86! | Median of medians | Every run (ms) |
|---|---:|---|
| (0, 0) | 0.5465 | 0.5264, 0.5263, 0.5263, 0.5667, 0.5669, 0.5665 |
| (4, 4) | 0.4866 | 0.4850, 0.4862, 0.4859, 0.4870, 0.5228, 0.5223 |
| (4, 6) | 0.5018 | 0.5019, 0.5013, 0.5016, 0.5016, 0.5423, 0.5408 |
| fixed | 0.6102 | 0.6060, 0.6450, 0.6434, 0.6053, 0.6036, 0.6143 |
| planned | 0.4909 | 0.4857, 0.4974, 0.4981, 0.4919, 0.4851, 0.4900 |

## Combined ranking · every timed group

Repeats are measurements of the same kernel, not additional languages. Order is the timing group’s position in this session. CPU frequency and load can change between groups.

| Rank | Implementation / trial | Median ms | Calls | Order |
|---:|---|---:|---:|---:|
| 1 | Form x86! (4, 6) · sweep | 0.453147 | 51 | 46 |
| 2 | Form x86! (4, 7) · sweep | 0.453616 | 51 | 42 |
| 3 | Form x86! (5, 1) · sweep | 0.453795 | 51 | 54 |
| 4 | Form x86! (4, 0) · sweep | 0.454370 | 51 | 41 |
| 5 | Form x86! (6, 4) · sweep | 0.456698 | 51 | 48 |
| 6 | Form x86! (1, 4) · sweep | 0.456805 | 51 | 47 |
| 7 | Form x86! (4, 2) · sweep | 0.458402 | 51 | 90 |
| 8 | Form x86! (4, 3) · sweep | 0.459058 | 51 | 89 |
| 9 | Form x86! (2, 5) · sweep | 0.473263 | 51 | 88 |
| 10 | Form x86! (7, 3) · sweep | 0.474205 | 51 | 45 |
| 11 | Form x86! (1, 3) · sweep | 0.474322 | 51 | 43 |
| 12 | Form x86! (1, 6) · sweep | 0.474493 | 51 | 44 |
| 13 | Form x86! (7, 2) · sweep | 0.474728 | 51 | 50 |
| 14 | Form x86! (2, 3) · sweep | 0.474805 | 51 | 53 |
| 15 | Form x86! (2, 7) · sweep | 0.474981 | 51 | 51 |
| 16 | Form x86! (0, 7) · sweep | 0.475009 | 51 | 38 |
| 17 | Form x86! (2, 6) · sweep | 0.475057 | 51 | 39 |
| 18 | Form x86! (3, 6) · sweep | 0.475065 | 51 | 40 |
| 19 | Form x86! (2, 0) · sweep | 0.475431 | 51 | 49 |
| 20 | Form x86! (6, 0) · sweep | 0.475614 | 51 | 52 |
| 21 | Form x86! (0, 2) · sweep | 0.480041 | 51 | 92 |
| 22 | Form x86! (4, 4) · retest 1 | 0.485029 | 51 | 103 |
| 23 | Form x86! planned batches · run 5 (Super Optimization) | 0.485134 | 51 | 35 |
| 24 | Form x86! (5, 5) · sweep | 0.485529 | 51 | 81 |
| 25 | Form x86! (5, 4) · sweep | 0.485562 | 51 | 63 |
| 26 | Form x86! planned batches · run 1 (Super Optimization) | 0.485677 | 51 | 27 |
| 27 | Form x86! (4, 4) · retest 3 | 0.485912 | 51 | 109 |
| 28 | Form x86! (4, 4) · retest 2 | 0.486203 | 51 | 106 |
| 29 | Form x86! (4, 5) · sweep | 0.486617 | 51 | 55 |
| 30 | Form x86! (4, 4) · retest 4 | 0.487018 | 51 | 112 |
| 31 | Form x86! (6, 2) · sweep | 0.488339 | 51 | 87 |
| 32 | Form x86! planned batches · run 6 (Super Optimization) | 0.489954 | 51 | 36 |
| 33 | Form x86! planned batches · run 4 (Super Optimization) | 0.491872 | 51 | 32 |
| 34 | Form x86! planned batches · run 2 (Super Optimization) | 0.497435 | 51 | 28 |
| 35 | Form x86! planned batches · run 3 (Super Optimization) | 0.498121 | 51 | 31 |
| 36 | Form x86! (5, 7) · sweep | 0.501176 | 51 | 79 |
| 37 | Form x86! (4, 6) · retest 2 | 0.501330 | 51 | 105 |
| 38 | Form x86! (5, 6) · sweep | 0.501489 | 51 | 58 |
| 39 | Form x86! (4, 6) · retest 4 | 0.501554 | 51 | 111 |
| 40 | Form x86! (4, 6) · retest 3 | 0.501597 | 51 | 110 |
| 41 | Form x86! (5, 2) · sweep | 0.501882 | 51 | 59 |
| 42 | Form x86! (4, 6) · retest 1 | 0.501912 | 51 | 104 |
| 43 | Form x86! (6, 5) · sweep | 0.502334 | 51 | 94 |
| 44 | Form x86! (7, 4) · sweep | 0.505425 | 51 | 83 |
| 45 | Form x86! (0, 5) · sweep | 0.505992 | 51 | 99 |
| 46 | Form x86! (1, 5) · sweep | 0.506121 | 51 | 61 |
| 47 | Form x86! (3, 5) · sweep | 0.506777 | 51 | 57 |
| 48 | Form x86! (0, 4) · sweep | 0.506882 | 51 | 74 |
| 49 | Form x86! (6, 7) · sweep | 0.521719 | 51 | 93 |
| 50 | Form x86! (4, 4) · retest 6 | 0.522271 | 51 | 118 |
| 51 | Form x86! (4, 4) · sweep | 0.522366 | 51 | 66 |
| 52 | Form x86! (4, 4) · retest 5 | 0.522810 | 51 | 115 |
| 53 | Form asm! AVX2 Myers (Super Optimization) | 0.522838 | 33 | 24 |
| 54 | Form x86! AVX2 Myers (Super Optimization) | 0.523219 | 33 | 25 |
| 55 | Form Sys AVX2 Myers (Super Optimization) | 0.523820 | 33 | 23 |
| 56 | Form x86! (7, 7) · sweep | 0.524823 | 51 | 95 |
| 57 | Form x86! (6, 3) · sweep | 0.525003 | 51 | 82 |
| 58 | Form x86! (3, 0) · sweep | 0.525021 | 51 | 91 |
| 59 | Form x86! (1, 7) · sweep | 0.525090 | 51 | 80 |
| 60 | Form x86! (1, 1) · sweep | 0.525155 | 51 | 62 |
| 61 | Form x86! (0, 3) · sweep | 0.525176 | 51 | 86 |
| 62 | Form x86! (1, 0) · sweep | 0.525188 | 51 | 84 |
| 63 | Form x86! (2, 1) · sweep | 0.525490 | 51 | 100 |
| 64 | Form x86! (0, 1) · sweep | 0.525587 | 51 | 56 |
| 65 | Form x86! (3, 2) · sweep | 0.525728 | 51 | 97 |
| 66 | Form x86! (1, 2) · sweep | 0.525924 | 51 | 85 |
| 67 | Form x86! (0, 0) · retest 3 | 0.526304 | 51 | 108 |
| 68 | Form x86! (0, 0) · retest 2 | 0.526339 | 51 | 107 |
| 69 | Form x86! (0, 0) · retest 1 | 0.526395 | 51 | 102 |
| 70 | Form x86! (6, 1) · sweep | 0.526444 | 51 | 98 |
| 71 | Form x86! (7, 6) · sweep | 0.527225 | 51 | 96 |
| 72 | Form x86! (0, 6) · sweep | 0.527413 | 51 | 101 |
| 73 | Form x86! (2, 2) · sweep | 0.528278 | 51 | 60 |
| 74 | Form x86! (3, 1) · sweep | 0.529295 | 51 | 64 |
| 75 | Form x86! (5, 0) · sweep | 0.538261 | 51 | 73 |
| 76 | Form x86! (4, 1) · sweep | 0.539257 | 51 | 65 |
| 77 | Form x86! (4, 6) · retest 6 | 0.540769 | 51 | 117 |
| 78 | Form x86! (5, 3) · sweep | 0.540990 | 51 | 67 |
| 79 | Form x86! (4, 6) · retest 5 | 0.542312 | 51 | 116 |
| 80 | Form x86! (7, 5) · sweep | 0.543929 | 51 | 76 |
| 81 | Form x86! (3, 4) · sweep | 0.544642 | 51 | 71 |
| 82 | Form x86! (2, 4) · sweep | 0.545107 | 51 | 72 |
| 83 | Form x86! (0, 0) · sweep | 0.565858 | 51 | 78 |
| 84 | Form x86! (7, 1) · sweep | 0.566027 | 51 | 70 |
| 85 | Form x86! (6, 6) · sweep | 0.566178 | 51 | 69 |
| 86 | Form x86! (3, 7) · sweep | 0.566255 | 51 | 68 |
| 87 | Form x86! (0, 0) · retest 6 | 0.566521 | 51 | 119 |
| 88 | Form x86! (0, 0) · retest 4 | 0.566654 | 51 | 113 |
| 89 | Form x86! (3, 3) · sweep | 0.566873 | 51 | 77 |
| 90 | Form x86! (0, 0) · retest 5 | 0.566925 | 51 | 114 |
| 91 | Form x86! (7, 0) · sweep | 0.566976 | 51 | 75 |
| 92 | Form x86! fixed batches · run 5 (Super Optimization) | 0.603608 | 51 | 34 |
| 93 | Form x86! fixed batches · run 4 (Super Optimization) | 0.605293 | 51 | 33 |
| 94 | Form x86! fixed batches · run 1 (Super Optimization) | 0.605990 | 51 | 26 |
| 95 | Form x86! fixed batches · run 6 (Super Optimization) | 0.614333 | 51 | 37 |
| 96 | Form x86! fixed batches · run 3 (Super Optimization) | 0.643364 | 51 | 30 |
| 97 | Form x86! fixed batches · run 2 (Super Optimization) | 0.645000 | 51 | 29 |
| 98 | LLVM IR | 1.351650 | 3 | 1 |
| 99 | C++ AVX2 Myers | 1.453390 | 31 | 22 |
| 100 | Mk SIMD | 9.395719 | 3 | 3 |
| 101 | ObjC | 31.570084 | 3 | 13 |
| 102 | Rust | 49.630970 | 3 | 5 |
| 103 | Mk scalar | 56.181274 | 3 | 2 |
| 104 | Swift | 60.409453 | 3 | 6 |
| 105 | C | 66.954227 | 3 | 4 |
| 106 | C++ scalar | 79.642100 | 5 | 18 |
| 107 | scalar x86-64 | 89.398900 | 5 | 19 |
| 108 | Zig | 100.441901 | 3 | 7 |
| 109 | Go | 101.364771 | 3 | 12 |
| 110 | Deno | 141.301881 | 3 | 9 |
| 111 | Bun | 144.786194 | 3 | 10 |
| 112 | Form Sys | 151.001000 | 5 | 20 |
| 113 | Form asm! | 158.818000 | 5 | 21 |
| 114 | Bun compiled | 161.835280 | 3 | 11 |
| 115 | Node | 216.868990 | 3 | 8 |
| 116 | PHP JIT | 1249.326708 | 3 | 15 |
| 117 | PHP | 2307.993605 | 3 | 14 |
| 118 | Ruby | 5543.017203 | 3 | 17 |
| 119 | Python | 8206.384505 | 3 | 16 |

History session: `6dcf59e623e94aa48dc59ba8114fb3e5`. GPU screening time is excluded because it does not compute edit distances.
