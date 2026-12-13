# Levenshtein · all runs

Intel(R) Core(TM) Ultra X9 388H · CPU 3 · 72 words · 2,556 pairs · checksum 554,324

26 main entries + 64 mask trials + 18 retests + 12 batch runs = **120 timed groups**. Times in ms. Lower is better.

## Main leaderboard

| Rank | Implementation | Median ms |
|---:|---|---:|
| 1 | Form Sys AVX2 Myers (Super Optimization) | 0.3307 |
| 2 | Form asm! AVX2 Myers (Super Optimization) | 0.3337 |
| 3 | Form x86! AVX2 Myers (Super Optimization) | 0.3405 |
| 4 | Zig AVX2 Myers | 1.0516 |
| 5 | C++ AVX2 Myers | 1.0690 |
| 6 | LLVM IR | 1.1837 |
| 7 | Rust (edlib) | 1.9400 |
| 8 | Mk SIMD | 7.9959 |
| 9 | ObjC | 25.1391 |
| 10 | Mk scalar | 48.2089 |
| 11 | Swift | 51.4782 |
| 12 | C | 58.9699 |
| 13 | C++ scalar | 70.2450 |
| 14 | scalar x86-64 | 70.3284 |
| 15 | Go | 82.0903 |
| 16 | Zig | 85.5890 |
| 17 | Bun compiled | 111.0697 |
| 18 | Bun | 111.0742 |
| 19 | Deno | 113.8562 |
| 20 | Form asm! | 117.9730 |
| 21 | Form Sys | 118.5630 |
| 22 | Node | 174.3072 |
| 23 | PHP JIT | 900.8496 |
| 24 | PHP | 2229.0038 |
| 25 | Ruby | 3780.2254 |
| 26 | Python | 5502.8996 |
| — | Blood | no public compiler found |
| — | ASM AVX-512 | AVX-512F unavailable |

All three Form AVX2 rows use byte-identical Myers loops and the same batch planner. Each median covers 33 interleaved calls. The plain Sys and asm! rows are the original scalar dynamic programs.

The three Form AVX2 rows, mask trials and batch controls include a shared C++ repeated-byte shortcut. It resolves 1,521 of 2,556 pairs by counting bytes. The remaining 1,035 pairs use Form Myers. All preprocessing and result assembly are timed.

Rust (edlib) uses unmodified rust-edlib 0.7.1 with a maximum-length hint, not a cutoff. This is the fastest independent Rust candidate tested, not the Form-derived Rust port. All 33 measured result lists were checked pairwise against scalar DP.

Zig AVX2 Myers uses a Zig four-lane kernel with the same C++ driver and pairwise checks as LLVM IR. Zig without AVX2 in the label is the separate scalar DP baseline.

Form x86!, C++ AVX2 and LLVM IR use Myers. The scalar and Mk SIMD entries use Wagner-Fischer. These are local implementations, not a reproduction of the chart.

## Form x86! · all 64 mask pairs (Super Optimization search)

Main Form rows and batch runs use asymmetric horizontal encoding. This historical mask sweep reconstructs the old symmetric joint recurrence. (4, 4) here is the prior control, not the new default. See discovery/retest.py for matched comparisons.

Row = first mask, column = second mask. Each cell is a 51-call median with planned batches. (0, 0) is the original mask sequence, (0, 4) changes the second mask and (4, 4) changes both. The fastest sweep result is **not** an independent confirmation.

| First / second | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| 0 | 0.3799 | 0.3685 | 0.3796 | 0.3797 | 0.3680 | 0.3574 | 0.3781 | 0.3591 |
| 1 | 0.3794 | 0.3764 | 0.3794 | 0.3694 | 0.3574 | 0.3620 | 0.3691 | 0.3791 |
| 2 | 0.3698 | 0.3686 | 0.3696 | 0.3685 | 0.3580 | 0.3686 | 0.3586 | 0.3692 |
| 3 | 0.3789 | 0.3782 | 0.3690 | 0.3795 | 0.3587 | 0.3593 | 0.3610 | 0.3696 |
| 4 | 0.3584 | 0.3707 | 0.3710 | 0.3711 | 0.3521 | 0.3525 | 0.3610 | 0.3593 |
| 5 | 0.3682 | 0.3617 | 0.3619 | 0.3607 | 0.3549 | 0.3621 | 0.3614 | 0.3713 |
| 6 | 0.3676 | 0.3673 | 0.3778 | 0.3777 | 0.3575 | 0.3678 | 0.3673 | 0.3777 |
| 7 | 0.3774 | 0.3673 | 0.3683 | 0.3683 | 0.3658 | 0.3608 | 0.3779 | 0.3777 |

## Retests and batch runs

Each listed number is a separate 51-call median, in execution order within its row. Retests alternate the original, symmetric control and sweep winner. If the winner duplicates either, all repeats are retained.

| Form x86! | Median of medians | Every run (ms) |
|---|---:|---|
| (0, 0) | 0.3791 | 0.3793, 0.3792, 0.3790, 0.3786, 0.3791, 0.3783 |
| (4, 4) | 0.3612 | 0.3613, 0.3612, 0.3612, 0.3602, 0.3616, 0.3615, 0.3613, 0.3612, 0.3609, 0.3617, 0.3610, 0.3607 |
| fixed | 0.3697 | 0.3693, 0.3698, 0.3693, 0.3708, 0.3702, 0.3695 |
| planned | 0.2963 | 0.2963, 0.2965, 0.2964, 0.2963, 0.2962, 0.2964 |

## Combined ranking · every timed group

Repeats are measurements of the same kernel, not additional languages. Order is the timing group’s position in this session. CPU frequency and load can change between groups.

| Rank | Implementation / trial | Median ms | Calls | Order |
|---:|---|---:|---:|---:|
| 1 | Form x86! planned batches · run 5 (Super Optimization) | 0.296217 | 51 | 36 |
| 2 | Form x86! planned batches · run 4 (Super Optimization) | 0.296260 | 51 | 33 |
| 3 | Form x86! planned batches · run 1 (Super Optimization) | 0.296267 | 51 | 28 |
| 4 | Form x86! planned batches · run 3 (Super Optimization) | 0.296357 | 51 | 32 |
| 5 | Form x86! planned batches · run 6 (Super Optimization) | 0.296387 | 51 | 37 |
| 6 | Form x86! planned batches · run 2 (Super Optimization) | 0.296480 | 51 | 29 |
| 7 | Form Sys AVX2 Myers (Super Optimization) | 0.330737 | 33 | 24 |
| 8 | Form asm! AVX2 Myers (Super Optimization) | 0.333668 | 33 | 25 |
| 9 | Form x86! AVX2 Myers (Super Optimization) | 0.340535 | 33 | 26 |
| 10 | Form x86! (4, 4) · sweep | 0.352069 | 51 | 67 |
| 11 | Form x86! (4, 5) · sweep | 0.352453 | 51 | 56 |
| 12 | Form x86! (5, 4) · sweep | 0.354944 | 51 | 64 |
| 13 | Form x86! (0, 5) · sweep | 0.357422 | 51 | 100 |
| 14 | Form x86! (1, 4) · sweep | 0.357445 | 51 | 48 |
| 15 | Form x86! (6, 4) · sweep | 0.357518 | 51 | 49 |
| 16 | Form x86! (2, 4) · sweep | 0.358014 | 51 | 73 |
| 17 | Form x86! (4, 0) · sweep | 0.358351 | 51 | 42 |
| 18 | Form x86! (2, 6) · sweep | 0.358599 | 51 | 40 |
| 19 | Form x86! (3, 4) · sweep | 0.358688 | 51 | 72 |
| 20 | Form x86! (0, 7) · sweep | 0.359073 | 51 | 39 |
| 21 | Form x86! (4, 7) · sweep | 0.359311 | 51 | 43 |
| 22 | Form x86! (3, 5) · sweep | 0.359328 | 51 | 58 |
| 23 | Form x86! (4, 4) · retest 4 | 0.360167 | 51 | 107 |
| 24 | Form x86! (4, 4) · retest 12 | 0.360703 | 51 | 119 |
| 25 | Form x86! (5, 3) · sweep | 0.360718 | 51 | 68 |
| 26 | Form x86! (7, 5) · sweep | 0.360817 | 51 | 77 |
| 27 | Form x86! (4, 4) · retest 9 | 0.360860 | 51 | 116 |
| 28 | Form x86! (3, 6) · sweep | 0.360966 | 51 | 41 |
| 29 | Form x86! (4, 4) · retest 11 | 0.360985 | 51 | 118 |
| 30 | Form x86! (4, 6) · sweep | 0.361012 | 51 | 47 |
| 31 | Form x86! (4, 4) · retest 2 | 0.361159 | 51 | 105 |
| 32 | Form x86! (4, 4) · retest 3 | 0.361161 | 51 | 106 |
| 33 | Form x86! (4, 4) · retest 8 | 0.361185 | 51 | 113 |
| 34 | Form x86! (4, 4) · retest 7 | 0.361302 | 51 | 112 |
| 35 | Form x86! (4, 4) · retest 1 | 0.361347 | 51 | 104 |
| 36 | Form x86! (5, 6) · sweep | 0.361363 | 51 | 59 |
| 37 | Form x86! (4, 4) · retest 6 | 0.361500 | 51 | 111 |
| 38 | Form x86! (4, 4) · retest 5 | 0.361594 | 51 | 110 |
| 39 | Form x86! (4, 4) · retest 10 | 0.361715 | 51 | 117 |
| 40 | Form x86! (5, 1) · sweep | 0.361732 | 51 | 55 |
| 41 | Form x86! (5, 2) · sweep | 0.361870 | 51 | 60 |
| 42 | Form x86! (1, 5) · sweep | 0.361957 | 51 | 62 |
| 43 | Form x86! (5, 5) · sweep | 0.362063 | 51 | 82 |
| 44 | Form x86! (7, 4) · sweep | 0.365803 | 51 | 84 |
| 45 | Form x86! (6, 6) · sweep | 0.367286 | 51 | 70 |
| 46 | Form x86! (7, 1) · sweep | 0.367313 | 51 | 71 |
| 47 | Form x86! (6, 1) · sweep | 0.367329 | 51 | 99 |
| 48 | Form x86! (6, 0) · sweep | 0.367647 | 51 | 53 |
| 49 | Form x86! (6, 5) · sweep | 0.367827 | 51 | 95 |
| 50 | Form x86! (0, 4) · sweep | 0.367962 | 51 | 75 |
| 51 | Form x86! (5, 0) · sweep | 0.368166 | 51 | 74 |
| 52 | Form x86! (7, 2) · sweep | 0.368281 | 51 | 51 |
| 53 | Form x86! (7, 3) · sweep | 0.368343 | 51 | 46 |
| 54 | Form x86! (2, 3) · sweep | 0.368496 | 51 | 54 |
| 55 | Form x86! (0, 1) · sweep | 0.368521 | 51 | 57 |
| 56 | Form x86! (2, 1) · sweep | 0.368583 | 51 | 101 |
| 57 | Form x86! (2, 5) · sweep | 0.368603 | 51 | 89 |
| 58 | Form x86! (3, 2) · sweep | 0.369037 | 51 | 98 |
| 59 | Form x86! (1, 6) · sweep | 0.369071 | 51 | 45 |
| 60 | Form x86! (2, 7) · sweep | 0.369214 | 51 | 52 |
| 61 | Form x86! fixed batches · run 3 (Super Optimization) | 0.369278 | 51 | 31 |
| 62 | Form x86! fixed batches · run 1 (Super Optimization) | 0.369299 | 51 | 27 |
| 63 | Form x86! (1, 3) · sweep | 0.369427 | 51 | 44 |
| 64 | Form x86! fixed batches · run 6 (Super Optimization) | 0.369526 | 51 | 38 |
| 65 | Form x86! (3, 7) · sweep | 0.369566 | 51 | 69 |
| 66 | Form x86! (2, 2) · sweep | 0.369648 | 51 | 61 |
| 67 | Form x86! fixed batches · run 2 (Super Optimization) | 0.369806 | 51 | 30 |
| 68 | Form x86! (2, 0) · sweep | 0.369825 | 51 | 50 |
| 69 | Form x86! fixed batches · run 5 (Super Optimization) | 0.370160 | 51 | 35 |
| 70 | Form x86! (4, 1) · sweep | 0.370692 | 51 | 66 |
| 71 | Form x86! fixed batches · run 4 (Super Optimization) | 0.370809 | 51 | 34 |
| 72 | Form x86! (4, 2) · sweep | 0.370989 | 51 | 91 |
| 73 | Form x86! (4, 3) · sweep | 0.371059 | 51 | 90 |
| 74 | Form x86! (5, 7) · sweep | 0.371272 | 51 | 80 |
| 75 | Form x86! (1, 1) · sweep | 0.376369 | 51 | 63 |
| 76 | Form x86! (7, 0) · sweep | 0.377422 | 51 | 76 |
| 77 | Form x86! (6, 7) · sweep | 0.377664 | 51 | 94 |
| 78 | Form x86! (7, 7) · sweep | 0.377687 | 51 | 96 |
| 79 | Form x86! (6, 3) · sweep | 0.377727 | 51 | 83 |
| 80 | Form x86! (6, 2) · sweep | 0.377761 | 51 | 88 |
| 81 | Form x86! (7, 6) · sweep | 0.377934 | 51 | 97 |
| 82 | Form x86! (0, 6) · sweep | 0.378133 | 51 | 102 |
| 83 | Form x86! (3, 1) · sweep | 0.378222 | 51 | 65 |
| 84 | Form x86! (0, 0) · retest 6 | 0.378303 | 51 | 120 |
| 85 | Form x86! (0, 0) · retest 4 | 0.378577 | 51 | 114 |
| 86 | Form x86! (3, 0) · sweep | 0.378878 | 51 | 92 |
| 87 | Form x86! (0, 0) · retest 3 | 0.379001 | 51 | 109 |
| 88 | Form x86! (0, 0) · retest 5 | 0.379121 | 51 | 115 |
| 89 | Form x86! (1, 7) · sweep | 0.379124 | 51 | 81 |
| 90 | Form x86! (0, 0) · retest 2 | 0.379234 | 51 | 108 |
| 91 | Form x86! (0, 0) · retest 1 | 0.379313 | 51 | 103 |
| 92 | Form x86! (1, 0) · sweep | 0.379386 | 51 | 85 |
| 93 | Form x86! (1, 2) · sweep | 0.379414 | 51 | 86 |
| 94 | Form x86! (3, 3) · sweep | 0.379546 | 51 | 78 |
| 95 | Form x86! (0, 2) · sweep | 0.379601 | 51 | 93 |
| 96 | Form x86! (0, 3) · sweep | 0.379745 | 51 | 87 |
| 97 | Form x86! (0, 0) · sweep | 0.379880 | 51 | 79 |
| 98 | Zig AVX2 Myers | 1.051600 | 3 | 1 |
| 99 | C++ AVX2 Myers | 1.068950 | 31 | 23 |
| 100 | LLVM IR | 1.183700 | 3 | 2 |
| 101 | Rust (edlib) | 1.939957 | 33 | 18 |
| 102 | Mk SIMD | 7.995861 | 3 | 4 |
| 103 | ObjC | 25.139060 | 3 | 13 |
| 104 | Mk scalar | 48.208896 | 3 | 3 |
| 105 | Swift | 51.478210 | 3 | 6 |
| 106 | C | 58.969873 | 3 | 5 |
| 107 | C++ scalar | 70.245000 | 5 | 19 |
| 108 | scalar x86-64 | 70.328400 | 5 | 20 |
| 109 | Go | 82.090269 | 3 | 12 |
| 110 | Zig | 85.589041 | 3 | 7 |
| 111 | Bun compiled | 111.069675 | 3 | 11 |
| 112 | Bun | 111.074212 | 3 | 10 |
| 113 | Deno | 113.856220 | 3 | 9 |
| 114 | Form asm! | 117.973000 | 5 | 22 |
| 115 | Form Sys | 118.563000 | 5 | 21 |
| 116 | Node | 174.307213 | 3 | 8 |
| 117 | PHP JIT | 900.849640 | 3 | 15 |
| 118 | PHP | 2229.003781 | 3 | 14 |
| 119 | Ruby | 3780.225424 | 3 | 17 |
| 120 | Python | 5502.899571 | 3 | 16 |

History session: `aa11ff67e3e7474bbe34b20aae724a3c`. GPU screening time is excluded because it does not compute edit distances.
