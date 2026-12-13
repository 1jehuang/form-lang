# Levenshtein · all runs

Intel(R) Core(TM) Ultra X9 388H · CPU 3 · 72 words · 2,556 pairs · checksum 554,324

26 main entries + 64 mask trials + 18 retests + 12 batch runs = **120 timed groups**. Times in ms. Lower is better.

## Main leaderboard

| Rank | Implementation | Median ms |
|---:|---|---:|
| 1 | Form asm! AVX2 Myers (Super Optimization) | 0.4621 |
| 2 | Form x86! AVX2 Myers (Super Optimization) | 0.4655 |
| 3 | Form Sys AVX2 Myers (Super Optimization) | 0.4659 |
| 4 | Rust AVX2 Myers | 0.5269 |
| 5 | Zig AVX2 Myers | 1.1966 |
| 6 | C++ AVX2 Myers | 1.3403 |
| 7 | LLVM IR | 1.3718 |
| 8 | Mk SIMD | 9.2813 |
| 9 | ObjC | 33.8250 |
| 10 | Mk scalar | 56.4964 |
| 11 | Swift | 60.5231 |
| 12 | C | 69.3320 |
| 13 | scalar x86-64 | 79.6772 |
| 14 | C++ scalar | 84.9489 |
| 15 | Zig | 105.5093 |
| 16 | Go | 121.5799 |
| 17 | Form asm! | 126.8380 |
| 18 | Form Sys | 126.8920 |
| 19 | Bun compiled | 148.0664 |
| 20 | Deno | 149.1646 |
| 21 | Bun | 159.7318 |
| 22 | Node | 228.6546 |
| 23 | PHP JIT | 2113.8675 |
| 24 | Ruby | 6694.3801 |
| 25 | PHP | 8278.7313 |
| 26 | Python | 8337.0571 |
| — | Blood | no public compiler found |
| — | ASM AVX-512 | AVX-512F unavailable |

All three Form AVX2 rows use byte-identical Myers loops and the same batch planner. Each median covers 33 interleaved calls. The plain Sys and asm! rows are the original scalar dynamic programs.

The three Form AVX2 rows, mask trials and batch controls include a shared C++ repeated-byte shortcut. It resolves 1,521 of 2,556 pairs by counting bytes. The remaining 1,035 pairs use Form Myers. All preprocessing and result assembly are timed.

Rust AVX2 Myers is a standalone Rust implementation. It times the repeated-byte shortcut, adaptive lane planning, profiles, SIMD sweeps and result assembly. Each of 33 measured outputs is checked pairwise against scalar DP.

Zig AVX2 Myers uses a Zig four-lane kernel with the same C++ driver and pairwise checks as LLVM IR. Zig without AVX2 in the label is the separate scalar DP baseline.

Form x86!, C++ AVX2 and LLVM IR use Myers. The scalar and Mk SIMD entries use Wagner-Fischer. These are local implementations, not a reproduction of the chart.

## Form x86! · all 64 mask pairs (Super Optimization search)

The two horizontal masks now share a sum. (0, 0) uses the original Boolean chains on that new factorization, not the previous full recurrence. See joint/retest.py for the independent old-versus-new comparison.

Row = first mask, column = second mask. Each cell is a 51-call median with planned batches. (0, 0) is the original mask sequence, (0, 4) changes the second mask and (4, 4) changes both. The fastest sweep result is **not** an independent confirmation.

| First / second | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| 0 | 0.4127 | 0.4126 | 0.4139 | 0.4125 | 0.4016 | 0.4008 | 0.4123 | 0.4137 |
| 1 | 0.4125 | 0.4125 | 0.4128 | 0.4124 | 0.4018 | 0.4012 | 0.4130 | 0.4131 |
| 2 | 0.4123 | 0.4123 | 0.4144 | 0.4124 | 0.4016 | 0.4016 | 0.4125 | 0.4118 |
| 3 | 0.4123 | 0.4115 | 0.4122 | 0.4136 | 0.4018 | 0.4017 | 0.4122 | 0.4132 |
| 4 | 0.4039 | 0.4041 | 0.4037 | 0.4034 | 0.3956 | 0.3938 | 0.4040 | 0.4033 |
| 5 | 0.4047 | 0.4040 | 0.4056 | 0.4036 | 0.3942 | 0.3945 | 0.4046 | 0.4044 |
| 6 | 0.4116 | 0.4109 | 0.4120 | 0.4108 | 0.4013 | 0.3998 | 0.4114 | 0.4110 |
| 7 | 0.4114 | 0.4104 | 0.4115 | 0.4107 | 0.4006 | 0.4003 | 0.4113 | 0.4107 |

## Retests and batch runs

Each listed number is a separate 51-call median, in execution order within its row. Retests alternate the original, current and sweep winner. If the winner duplicates either, all repeats are retained. Batch runs use both optimized masks.

| Form x86! | Median of medians | Every run (ms) |
|---|---:|---|
| (0, 0) | 0.4130 | 0.4122, 0.4125, 0.4134, 0.4131, 0.4130, 0.4130 |
| (4, 4) | 0.3948 | 0.3948, 0.3946, 0.3947, 0.3948, 0.3948, 0.3953 |
| (4, 5) | 0.3943 | 0.3941, 0.3946, 0.3945, 0.3945, 0.3939, 0.3940 |
| fixed | 0.4768 | 0.4770, 0.4769, 0.4767, 0.4762, 0.4763, 0.4771 |
| planned | 0.3937 | 0.3945, 0.3932, 0.3940, 0.3943, 0.3933, 0.3935 |

## Combined ranking · every timed group

Repeats are measurements of the same kernel, not additional languages. Order is the timing group’s position in this session. CPU frequency and load can change between groups.

| Rank | Implementation / trial | Median ms | Calls | Order |
|---:|---|---:|---:|---:|
| 1 | Form x86! planned batches · run 2 (Super Optimization) | 0.393168 | 51 | 29 |
| 2 | Form x86! planned batches · run 5 (Super Optimization) | 0.393315 | 51 | 36 |
| 3 | Form x86! planned batches · run 6 (Super Optimization) | 0.393453 | 51 | 37 |
| 4 | Form x86! (4, 5) · sweep | 0.393842 | 51 | 56 |
| 5 | Form x86! (4, 5) · retest 5 | 0.393935 | 51 | 117 |
| 6 | Form x86! planned batches · run 3 (Super Optimization) | 0.393987 | 51 | 32 |
| 7 | Form x86! (4, 5) · retest 6 | 0.394025 | 51 | 118 |
| 8 | Form x86! (4, 5) · retest 1 | 0.394118 | 51 | 105 |
| 9 | Form x86! (5, 4) · sweep | 0.394196 | 51 | 64 |
| 10 | Form x86! planned batches · run 4 (Super Optimization) | 0.394331 | 51 | 33 |
| 11 | Form x86! planned batches · run 1 (Super Optimization) | 0.394479 | 51 | 28 |
| 12 | Form x86! (4, 5) · retest 3 | 0.394480 | 51 | 111 |
| 13 | Form x86! (4, 5) · retest 4 | 0.394484 | 51 | 112 |
| 14 | Form x86! (5, 5) · sweep | 0.394496 | 51 | 82 |
| 15 | Form x86! (4, 5) · retest 2 | 0.394581 | 51 | 106 |
| 16 | Form x86! (4, 4) · retest 2 | 0.394630 | 51 | 107 |
| 17 | Form x86! (4, 4) · retest 3 | 0.394736 | 51 | 110 |
| 18 | Form x86! (4, 4) · retest 4 | 0.394759 | 51 | 113 |
| 19 | Form x86! (4, 4) · retest 5 | 0.394781 | 51 | 116 |
| 20 | Form x86! (4, 4) · retest 1 | 0.394807 | 51 | 104 |
| 21 | Form x86! (4, 4) · retest 6 | 0.395339 | 51 | 119 |
| 22 | Form x86! (4, 4) · sweep | 0.395555 | 51 | 67 |
| 23 | Form x86! (6, 5) · sweep | 0.399830 | 51 | 95 |
| 24 | Form x86! (7, 5) · sweep | 0.400270 | 51 | 77 |
| 25 | Form x86! (7, 4) · sweep | 0.400625 | 51 | 84 |
| 26 | Form x86! (0, 5) · sweep | 0.400781 | 51 | 100 |
| 27 | Form x86! (1, 5) · sweep | 0.401219 | 51 | 62 |
| 28 | Form x86! (6, 4) · sweep | 0.401315 | 51 | 49 |
| 29 | Form x86! (2, 4) · sweep | 0.401575 | 51 | 73 |
| 30 | Form x86! (2, 5) · sweep | 0.401627 | 51 | 89 |
| 31 | Form x86! (0, 4) · sweep | 0.401634 | 51 | 75 |
| 32 | Form x86! (3, 5) · sweep | 0.401743 | 51 | 58 |
| 33 | Form x86! (1, 4) · sweep | 0.401791 | 51 | 48 |
| 34 | Form x86! (3, 4) · sweep | 0.401848 | 51 | 72 |
| 35 | Form x86! (4, 7) · sweep | 0.403324 | 51 | 43 |
| 36 | Form x86! (4, 3) · sweep | 0.403424 | 51 | 90 |
| 37 | Form x86! (5, 3) · sweep | 0.403556 | 51 | 68 |
| 38 | Form x86! (4, 2) · sweep | 0.403746 | 51 | 91 |
| 39 | Form x86! (4, 0) · sweep | 0.403929 | 51 | 42 |
| 40 | Form x86! (4, 6) · sweep | 0.404022 | 51 | 47 |
| 41 | Form x86! (5, 1) · sweep | 0.404048 | 51 | 55 |
| 42 | Form x86! (4, 1) · sweep | 0.404108 | 51 | 66 |
| 43 | Form x86! (5, 7) · sweep | 0.404370 | 51 | 80 |
| 44 | Form x86! (5, 6) · sweep | 0.404614 | 51 | 59 |
| 45 | Form x86! (5, 0) · sweep | 0.404738 | 51 | 74 |
| 46 | Form x86! (5, 2) · sweep | 0.405644 | 51 | 60 |
| 47 | Form x86! (7, 1) · sweep | 0.410381 | 51 | 71 |
| 48 | Form x86! (7, 7) · sweep | 0.410670 | 51 | 96 |
| 49 | Form x86! (7, 3) · sweep | 0.410741 | 51 | 46 |
| 50 | Form x86! (6, 3) · sweep | 0.410750 | 51 | 83 |
| 51 | Form x86! (6, 1) · sweep | 0.410912 | 51 | 99 |
| 52 | Form x86! (6, 7) · sweep | 0.411042 | 51 | 94 |
| 53 | Form x86! (7, 6) · sweep | 0.411282 | 51 | 97 |
| 54 | Form x86! (6, 6) · sweep | 0.411375 | 51 | 70 |
| 55 | Form x86! (7, 0) · sweep | 0.411383 | 51 | 76 |
| 56 | Form x86! (7, 2) · sweep | 0.411469 | 51 | 51 |
| 57 | Form x86! (3, 1) · sweep | 0.411541 | 51 | 65 |
| 58 | Form x86! (6, 0) · sweep | 0.411619 | 51 | 53 |
| 59 | Form x86! (2, 7) · sweep | 0.411828 | 51 | 52 |
| 60 | Form x86! (6, 2) · sweep | 0.411993 | 51 | 88 |
| 61 | Form x86! (3, 2) · sweep | 0.412173 | 51 | 98 |
| 62 | Form x86! (0, 0) · retest 1 | 0.412184 | 51 | 103 |
| 63 | Form x86! (3, 6) · sweep | 0.412214 | 51 | 41 |
| 64 | Form x86! (2, 0) · sweep | 0.412263 | 51 | 50 |
| 65 | Form x86! (0, 6) · sweep | 0.412282 | 51 | 102 |
| 66 | Form x86! (2, 1) · sweep | 0.412292 | 51 | 101 |
| 67 | Form x86! (3, 0) · sweep | 0.412334 | 51 | 92 |
| 68 | Form x86! (1, 3) · sweep | 0.412408 | 51 | 44 |
| 69 | Form x86! (2, 3) · sweep | 0.412426 | 51 | 54 |
| 70 | Form x86! (1, 1) · sweep | 0.412456 | 51 | 63 |
| 71 | Form x86! (2, 6) · sweep | 0.412486 | 51 | 40 |
| 72 | Form x86! (0, 3) · sweep | 0.412507 | 51 | 87 |
| 73 | Form x86! (0, 0) · retest 2 | 0.412524 | 51 | 108 |
| 74 | Form x86! (1, 0) · sweep | 0.412528 | 51 | 85 |
| 75 | Form x86! (0, 1) · sweep | 0.412638 | 51 | 57 |
| 76 | Form x86! (0, 0) · sweep | 0.412678 | 51 | 79 |
| 77 | Form x86! (1, 2) · sweep | 0.412819 | 51 | 86 |
| 78 | Form x86! (1, 6) · sweep | 0.412954 | 51 | 45 |
| 79 | Form x86! (0, 0) · retest 6 | 0.412964 | 51 | 120 |
| 80 | Form x86! (0, 0) · retest 5 | 0.413027 | 51 | 115 |
| 81 | Form x86! (0, 0) · retest 4 | 0.413085 | 51 | 114 |
| 82 | Form x86! (1, 7) · sweep | 0.413096 | 51 | 81 |
| 83 | Form x86! (3, 7) · sweep | 0.413169 | 51 | 69 |
| 84 | Form x86! (0, 0) · retest 3 | 0.413412 | 51 | 109 |
| 85 | Form x86! (3, 3) · sweep | 0.413646 | 51 | 78 |
| 86 | Form x86! (0, 7) · sweep | 0.413735 | 51 | 39 |
| 87 | Form x86! (0, 2) · sweep | 0.413878 | 51 | 93 |
| 88 | Form x86! (2, 2) · sweep | 0.414416 | 51 | 61 |
| 89 | Form asm! AVX2 Myers (Super Optimization) | 0.462062 | 33 | 25 |
| 90 | Form x86! AVX2 Myers (Super Optimization) | 0.465513 | 33 | 26 |
| 91 | Form Sys AVX2 Myers (Super Optimization) | 0.465923 | 33 | 24 |
| 92 | Form x86! fixed batches · run 4 (Super Optimization) | 0.476241 | 51 | 34 |
| 93 | Form x86! fixed batches · run 5 (Super Optimization) | 0.476297 | 51 | 35 |
| 94 | Form x86! fixed batches · run 3 (Super Optimization) | 0.476685 | 51 | 31 |
| 95 | Form x86! fixed batches · run 2 (Super Optimization) | 0.476910 | 51 | 30 |
| 96 | Form x86! fixed batches · run 1 (Super Optimization) | 0.477028 | 51 | 27 |
| 97 | Form x86! fixed batches · run 6 (Super Optimization) | 0.477123 | 51 | 38 |
| 98 | Rust AVX2 Myers | 0.526874 | 33 | 18 |
| 99 | Zig AVX2 Myers | 1.196580 | 3 | 1 |
| 100 | C++ AVX2 Myers | 1.340270 | 31 | 23 |
| 101 | LLVM IR | 1.371840 | 3 | 2 |
| 102 | Mk SIMD | 9.281292 | 3 | 4 |
| 103 | ObjC | 33.824990 | 3 | 13 |
| 104 | Mk scalar | 56.496435 | 3 | 3 |
| 105 | Swift | 60.523101 | 3 | 6 |
| 106 | C | 69.331965 | 3 | 5 |
| 107 | scalar x86-64 | 79.677200 | 5 | 20 |
| 108 | C++ scalar | 84.948900 | 5 | 19 |
| 109 | Zig | 105.509331 | 3 | 7 |
| 110 | Go | 121.579941 | 3 | 12 |
| 111 | Form asm! | 126.838000 | 5 | 22 |
| 112 | Form Sys | 126.892000 | 5 | 21 |
| 113 | Bun compiled | 148.066364 | 3 | 11 |
| 114 | Deno | 149.164563 | 3 | 9 |
| 115 | Bun | 159.731759 | 3 | 10 |
| 116 | Node | 228.654576 | 3 | 8 |
| 117 | PHP JIT | 2113.867527 | 3 | 15 |
| 118 | Ruby | 6694.380095 | 3 | 17 |
| 119 | PHP | 8278.731310 | 3 | 14 |
| 120 | Python | 8337.057144 | 3 | 16 |

History session: `0eb7c7c3580d47bc86cf2608e319a736`. GPU screening time is excluded because it does not compute edit distances.
