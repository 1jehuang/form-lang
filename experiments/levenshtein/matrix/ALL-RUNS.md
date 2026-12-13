# Levenshtein · all runs

Intel(R) Core(TM) Ultra X9 388H · CPU 3 · 72 words · 2,556 pairs · checksum 554,324

26 main entries + 64 mask trials + 18 retests + 12 batch runs = **120 timed groups**. Times in ms. Lower is better.

## Main leaderboard

| Rank | Implementation | Median ms |
|---:|---|---:|
| 1 | Form x86! AVX2 Myers (Super Optimization) | 0.2791 |
| 2 | Form asm! AVX2 Myers (Super Optimization) | 0.2799 |
| 3 | Form Sys AVX2 Myers (Super Optimization) | 0.2802 |
| 4 | Zig AVX2 Myers | 1.1073 |
| 5 | C++ AVX2 Myers | 1.2213 |
| 6 | LLVM IR | 1.2219 |
| 7 | Rust (edlib) | 2.1322 |
| 8 | Mk SIMD | 8.9703 |
| 9 | ObjC | 29.4234 |
| 10 | Mk scalar | 53.3307 |
| 11 | Swift | 57.4580 |
| 12 | C | 64.9163 |
| 13 | C++ scalar | 76.4145 |
| 14 | scalar x86-64 | 77.9696 |
| 15 | Go | 93.4545 |
| 16 | Zig | 99.3784 |
| 17 | Form Sys | 126.1860 |
| 18 | Form asm! | 137.9490 |
| 19 | Bun compiled | 146.2852 |
| 20 | Bun | 155.0671 |
| 21 | Deno | 165.0932 |
| 22 | Node | 254.4133 |
| 23 | PHP JIT | 1051.2204 |
| 24 | PHP | 2385.7860 |
| 25 | Ruby | 4468.1973 |
| 26 | Python | 6999.1529 |
| — | Blood | no public compiler found |
| — | ASM AVX-512 | AVX-512F unavailable |

All three Form AVX2 rows use byte-identical Myers loops and the same batch planner. Each median covers 33 interleaved calls. The plain Sys and asm! rows are the original scalar dynamic programs.

The three Form AVX2 rows, mask trials and batch controls include a shared C++ repeated-byte shortcut. It resolves 1,521 of 2,556 pairs by counting bytes. The remaining 1,035 pairs use Form Myers. All preprocessing and result assembly are timed.

The nine equal-length 750-byte words use overlapping triple windows on the main Form paths. Their 36 pairs take nine vector text sweeps per block instead of twelve. The historical mask controls do not use this specialization.

The shared C++ driver builds six overlapping pattern lanes with AVX2 compares and movemasks when the observed byte range is narrow. Alphabet detection and profile construction are timed.

The main Form paths now clip equal-length suffixes to an exact block corridor. Sweeps no longer visit every text byte. Full-sweep lower bounds apply only to the unclipped control.

Rust (edlib) uses unmodified rust-edlib 0.7.1 with a maximum-length hint, not a cutoff. This is the fastest independent Rust candidate tested, not the Form-derived Rust port. All 33 measured result lists were checked pairwise against scalar DP.

Zig AVX2 Myers uses a Zig four-lane kernel with the same C++ driver and pairwise checks as LLVM IR. Zig without AVX2 in the label is the separate scalar DP baseline.

Form x86!, C++ AVX2 and LLVM IR use Myers. The scalar and Mk SIMD entries use Wagner-Fischer. These are local implementations, not a reproduction of the chart.

## Form x86! · all 64 mask pairs (Super Optimization search)

Main Form rows and batch runs use asymmetric horizontal encoding. This historical mask sweep reconstructs the old symmetric joint recurrence. (4, 4) here is the prior control, not the new default. See discovery/retest.py for matched comparisons.

Row = first mask, column = second mask. Each cell is a 51-call median with planned batches. (0, 0) is the original mask sequence, (0, 4) changes the second mask and (4, 4) changes both. The fastest sweep result is **not** an independent confirmation.

| First / second | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| 0 | 0.3780 | 0.3782 | 0.3781 | 0.3788 | 0.3655 | 0.3654 | 0.3776 | 0.3788 |
| 1 | 0.3761 | 0.3786 | 0.3784 | 0.3781 | 0.3652 | 0.3670 | 0.3774 | 0.3769 |
| 2 | 0.3779 | 0.3783 | 0.3779 | 0.3782 | 0.3667 | 0.3656 | 0.3782 | 0.3780 |
| 3 | 0.3776 | 0.3779 | 0.3778 | 0.3784 | 0.3648 | 0.3661 | 0.3770 | 0.3776 |
| 4 | 0.3685 | 0.3702 | 0.3707 | 0.3701 | 0.3581 | 0.3596 | 0.3692 | 0.3698 |
| 5 | 0.3690 | 0.3703 | 0.3699 | 0.3698 | 0.3595 | 0.3606 | 0.3699 | 0.3702 |
| 6 | 0.3766 | 0.3769 | 0.3762 | 0.3768 | 0.3643 | 0.3674 | 0.3763 | 0.3839 |
| 7 | 0.3767 | 0.3769 | 0.3767 | 0.3763 | 0.3636 | 0.3650 | 0.3768 | 0.3871 |

## Retests and batch runs

Each listed number is a separate 51-call median, in execution order within its row. Retests alternate the original, symmetric control and sweep winner. If the winner duplicates either, all repeats are retained.

| Form x86! | Median of medians | Every run (ms) |
|---|---:|---|
| (0, 0) | 0.3871 | 0.3866, 0.3876, 0.3882, 0.3771, 0.3781, 0.3891 |
| (4, 4) | 0.3644 | 0.3652, 0.3584, 0.3612, 0.3695, 0.3670, 0.3582, 0.3593, 0.3588, 0.3636, 0.3690, 0.3664, 0.3691 |
| fixed | 0.5868 | 0.5869, 0.5862, 0.5723, 0.5871, 0.5867, 0.5892 |
| planned | 0.3788 | 0.3791, 0.3728, 0.3788, 0.3790, 0.3781, 0.3788 |

## Combined ranking · every timed group

Repeats are measurements of the same kernel, not additional languages. Order is the timing group’s position in this session. CPU frequency and load can change between groups.

| Rank | Implementation / trial | Median ms | Calls | Order |
|---:|---|---:|---:|---:|
| 1 | Form x86! AVX2 Myers (Super Optimization) | 0.279078 | 33 | 26 |
| 2 | Form asm! AVX2 Myers (Super Optimization) | 0.279896 | 33 | 25 |
| 3 | Form Sys AVX2 Myers (Super Optimization) | 0.280154 | 33 | 24 |
| 4 | Form x86! (4, 4) · sweep | 0.358132 | 51 | 67 |
| 5 | Form x86! (4, 4) · retest 6 | 0.358192 | 51 | 111 |
| 6 | Form x86! (4, 4) · retest 2 | 0.358408 | 51 | 105 |
| 7 | Form x86! (4, 4) · retest 8 | 0.358762 | 51 | 113 |
| 8 | Form x86! (4, 4) · retest 7 | 0.359260 | 51 | 112 |
| 9 | Form x86! (5, 4) · sweep | 0.359479 | 51 | 64 |
| 10 | Form x86! (4, 5) · sweep | 0.359559 | 51 | 56 |
| 11 | Form x86! (5, 5) · sweep | 0.360555 | 51 | 82 |
| 12 | Form x86! (4, 4) · retest 3 | 0.361195 | 51 | 106 |
| 13 | Form x86! (7, 4) · sweep | 0.363624 | 51 | 84 |
| 14 | Form x86! (4, 4) · retest 9 | 0.363624 | 51 | 116 |
| 15 | Form x86! (6, 4) · sweep | 0.364252 | 51 | 49 |
| 16 | Form x86! (3, 4) · sweep | 0.364802 | 51 | 72 |
| 17 | Form x86! (7, 5) · sweep | 0.365032 | 51 | 77 |
| 18 | Form x86! (4, 4) · retest 1 | 0.365190 | 51 | 104 |
| 19 | Form x86! (1, 4) · sweep | 0.365230 | 51 | 48 |
| 20 | Form x86! (0, 5) · sweep | 0.365444 | 51 | 100 |
| 21 | Form x86! (0, 4) · sweep | 0.365479 | 51 | 75 |
| 22 | Form x86! (2, 5) · sweep | 0.365643 | 51 | 89 |
| 23 | Form x86! (3, 5) · sweep | 0.366146 | 51 | 58 |
| 24 | Form x86! (4, 4) · retest 11 | 0.366383 | 51 | 118 |
| 25 | Form x86! (2, 4) · sweep | 0.366654 | 51 | 73 |
| 26 | Form x86! (4, 4) · retest 5 | 0.366978 | 51 | 110 |
| 27 | Form x86! (1, 5) · sweep | 0.366994 | 51 | 62 |
| 28 | Form x86! (6, 5) · sweep | 0.367399 | 51 | 95 |
| 29 | Form x86! (4, 0) · sweep | 0.368526 | 51 | 42 |
| 30 | Form x86! (5, 0) · sweep | 0.368999 | 51 | 74 |
| 31 | Form x86! (4, 4) · retest 10 | 0.369039 | 51 | 117 |
| 32 | Form x86! (4, 4) · retest 12 | 0.369138 | 51 | 119 |
| 33 | Form x86! (4, 6) · sweep | 0.369248 | 51 | 47 |
| 34 | Form x86! (4, 4) · retest 4 | 0.369530 | 51 | 107 |
| 35 | Form x86! (4, 7) · sweep | 0.369768 | 51 | 43 |
| 36 | Form x86! (5, 3) · sweep | 0.369815 | 51 | 68 |
| 37 | Form x86! (5, 2) · sweep | 0.369872 | 51 | 60 |
| 38 | Form x86! (5, 6) · sweep | 0.369917 | 51 | 59 |
| 39 | Form x86! (4, 3) · sweep | 0.370063 | 51 | 90 |
| 40 | Form x86! (4, 1) · sweep | 0.370157 | 51 | 66 |
| 41 | Form x86! (5, 7) · sweep | 0.370163 | 51 | 80 |
| 42 | Form x86! (5, 1) · sweep | 0.370289 | 51 | 55 |
| 43 | Form x86! (4, 2) · sweep | 0.370666 | 51 | 91 |
| 44 | Form x86! planned batches · run 2 (Super Optimization) | 0.372833 | 51 | 29 |
| 45 | Form x86! (1, 0) · sweep | 0.376089 | 51 | 85 |
| 46 | Form x86! (6, 2) · sweep | 0.376239 | 51 | 88 |
| 47 | Form x86! (7, 3) · sweep | 0.376318 | 51 | 46 |
| 48 | Form x86! (6, 6) · sweep | 0.376330 | 51 | 70 |
| 49 | Form x86! (6, 0) · sweep | 0.376631 | 51 | 53 |
| 50 | Form x86! (7, 2) · sweep | 0.376678 | 51 | 51 |
| 51 | Form x86! (7, 0) · sweep | 0.376683 | 51 | 76 |
| 52 | Form x86! (7, 6) · sweep | 0.376779 | 51 | 97 |
| 53 | Form x86! (6, 3) · sweep | 0.376796 | 51 | 83 |
| 54 | Form x86! (6, 1) · sweep | 0.376894 | 51 | 99 |
| 55 | Form x86! (7, 1) · sweep | 0.376916 | 51 | 71 |
| 56 | Form x86! (1, 7) · sweep | 0.376936 | 51 | 81 |
| 57 | Form x86! (3, 6) · sweep | 0.377049 | 51 | 41 |
| 58 | Form x86! (0, 0) · retest 4 | 0.377114 | 51 | 114 |
| 59 | Form x86! (1, 6) · sweep | 0.377383 | 51 | 45 |
| 60 | Form x86! (0, 6) · sweep | 0.377562 | 51 | 102 |
| 61 | Form x86! (3, 7) · sweep | 0.377568 | 51 | 69 |
| 62 | Form x86! (3, 0) · sweep | 0.377624 | 51 | 92 |
| 63 | Form x86! (3, 2) · sweep | 0.377829 | 51 | 98 |
| 64 | Form x86! (3, 1) · sweep | 0.377882 | 51 | 65 |
| 65 | Form x86! (2, 0) · sweep | 0.377917 | 51 | 50 |
| 66 | Form x86! (2, 2) · sweep | 0.377931 | 51 | 61 |
| 67 | Form x86! (2, 7) · sweep | 0.378033 | 51 | 52 |
| 68 | Form x86! (0, 0) · sweep | 0.378047 | 51 | 79 |
| 69 | Form x86! planned batches · run 5 (Super Optimization) | 0.378066 | 51 | 36 |
| 70 | Form x86! (1, 3) · sweep | 0.378079 | 51 | 44 |
| 71 | Form x86! (0, 0) · retest 5 | 0.378111 | 51 | 115 |
| 72 | Form x86! (0, 2) · sweep | 0.378134 | 51 | 93 |
| 73 | Form x86! (0, 1) · sweep | 0.378151 | 51 | 57 |
| 74 | Form x86! (2, 3) · sweep | 0.378153 | 51 | 54 |
| 75 | Form x86! (2, 6) · sweep | 0.378180 | 51 | 40 |
| 76 | Form x86! (2, 1) · sweep | 0.378285 | 51 | 101 |
| 77 | Form x86! (1, 2) · sweep | 0.378360 | 51 | 86 |
| 78 | Form x86! (3, 3) · sweep | 0.378425 | 51 | 78 |
| 79 | Form x86! (1, 1) · sweep | 0.378568 | 51 | 63 |
| 80 | Form x86! (0, 7) · sweep | 0.378773 | 51 | 39 |
| 81 | Form x86! planned batches · run 6 (Super Optimization) | 0.378801 | 51 | 37 |
| 82 | Form x86! (0, 3) · sweep | 0.378825 | 51 | 87 |
| 83 | Form x86! planned batches · run 3 (Super Optimization) | 0.378840 | 51 | 32 |
| 84 | Form x86! planned batches · run 4 (Super Optimization) | 0.379037 | 51 | 33 |
| 85 | Form x86! planned batches · run 1 (Super Optimization) | 0.379145 | 51 | 28 |
| 86 | Form x86! (6, 7) · sweep | 0.383858 | 51 | 94 |
| 87 | Form x86! (0, 0) · retest 1 | 0.386608 | 51 | 103 |
| 88 | Form x86! (7, 7) · sweep | 0.387076 | 51 | 96 |
| 89 | Form x86! (0, 0) · retest 2 | 0.387558 | 51 | 108 |
| 90 | Form x86! (0, 0) · retest 3 | 0.388231 | 51 | 109 |
| 91 | Form x86! (0, 0) · retest 6 | 0.389053 | 51 | 120 |
| 92 | Form x86! fixed batches · run 3 (Super Optimization) | 0.572314 | 51 | 31 |
| 93 | Form x86! fixed batches · run 2 (Super Optimization) | 0.586194 | 51 | 30 |
| 94 | Form x86! fixed batches · run 5 (Super Optimization) | 0.586707 | 51 | 35 |
| 95 | Form x86! fixed batches · run 1 (Super Optimization) | 0.586870 | 51 | 27 |
| 96 | Form x86! fixed batches · run 4 (Super Optimization) | 0.587118 | 51 | 34 |
| 97 | Form x86! fixed batches · run 6 (Super Optimization) | 0.589200 | 51 | 38 |
| 98 | Zig AVX2 Myers | 1.107300 | 3 | 1 |
| 99 | C++ AVX2 Myers | 1.221260 | 31 | 23 |
| 100 | LLVM IR | 1.221870 | 3 | 2 |
| 101 | Rust (edlib) | 2.132220 | 33 | 18 |
| 102 | Mk SIMD | 8.970335 | 3 | 4 |
| 103 | ObjC | 29.423417 | 3 | 13 |
| 104 | Mk scalar | 53.330702 | 3 | 3 |
| 105 | Swift | 57.457958 | 3 | 6 |
| 106 | C | 64.916290 | 3 | 5 |
| 107 | C++ scalar | 76.414500 | 5 | 19 |
| 108 | scalar x86-64 | 77.969600 | 5 | 20 |
| 109 | Go | 93.454525 | 3 | 12 |
| 110 | Zig | 99.378380 | 3 | 7 |
| 111 | Form Sys | 126.186000 | 5 | 21 |
| 112 | Form asm! | 137.949000 | 5 | 22 |
| 113 | Bun compiled | 146.285176 | 3 | 11 |
| 114 | Bun | 155.067067 | 3 | 10 |
| 115 | Deno | 165.093164 | 3 | 9 |
| 116 | Node | 254.413341 | 3 | 8 |
| 117 | PHP JIT | 1051.220448 | 3 | 15 |
| 118 | PHP | 2385.785975 | 3 | 14 |
| 119 | Ruby | 4468.197270 | 3 | 17 |
| 120 | Python | 6999.152878 | 3 | 16 |

History session: `7c4d14b5acb74bbca7a06fa66866c460`. GPU screening time is excluded because it does not compute edit distances.
