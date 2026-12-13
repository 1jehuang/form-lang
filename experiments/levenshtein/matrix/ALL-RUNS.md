# Levenshtein · all runs

Intel(R) Core(TM) Ultra X9 388H · CPU 3 · 72 words · 2,556 pairs · checksum 554,324

26 main entries + 64 mask trials + 18 retests + 12 batch runs = **120 timed groups**. Times in ms. Lower is better.

## Main leaderboard

| Rank | Implementation | Median ms |
|---:|---|---:|
| 1 | Form x86! AVX2 Myers (Super Optimization) | 0.2649 |
| 2 | Form Sys AVX2 Myers (Super Optimization) | 0.2651 |
| 3 | Form asm! AVX2 Myers (Super Optimization) | 0.2652 |
| 4 | C++ AVX2 Myers | 1.0032 |
| 5 | Zig AVX2 Myers | 1.1956 |
| 6 | LLVM IR | 1.3607 |
| 7 | Rust (edlib) | 2.2440 |
| 8 | Mk SIMD | 9.8709 |
| 9 | ObjC | 31.2814 |
| 10 | Mk scalar | 59.5616 |
| 11 | scalar x86-64 | 65.2427 |
| 12 | C++ scalar | 65.8546 |
| 13 | Swift | 68.0451 |
| 14 | C | 73.0847 |
| 15 | Go | 96.2380 |
| 16 | Zig | 105.0879 |
| 17 | Form asm! | 106.5640 |
| 18 | Form Sys | 108.1730 |
| 19 | Deno | 140.5560 |
| 20 | Bun | 144.7045 |
| 21 | Bun compiled | 145.4361 |
| 22 | Node | 211.0534 |
| 23 | PHP JIT | 914.5998 |
| 24 | PHP | 2280.3041 |
| 25 | Ruby | 3934.9882 |
| 26 | Python | 5434.4831 |
| — | Blood | no public compiler found |
| — | ASM AVX-512 | AVX-512F unavailable |

All three Form AVX2 rows use byte-identical Myers loops and the same batch planner. Each median covers 33 interleaved calls. The plain Sys and asm! rows are the original scalar dynamic programs.

The three Form AVX2 rows, mask trials and batch controls include a shared C++ repeated-byte shortcut. It resolves 1,521 of 2,556 pairs by counting bytes. The remaining 1,035 pairs use Form Myers. All preprocessing and result assembly are timed.

The nine equal-length 750-byte words use overlapping triple windows on the main Form paths. Their 36 pairs take nine vector text sweeps per block instead of twelve. The historical mask controls do not use this specialization.

The shared C++ driver builds six overlapping pattern lanes with AVX2 compares and movemasks when the observed byte range is narrow. Alphabet detection and profile construction are timed.

Rust (edlib) uses unmodified rust-edlib 0.7.1 with a maximum-length hint, not a cutoff. This is the fastest independent Rust candidate tested, not the Form-derived Rust port. All 33 measured result lists were checked pairwise against scalar DP.

Zig AVX2 Myers uses a Zig four-lane kernel with the same C++ driver and pairwise checks as LLVM IR. Zig without AVX2 in the label is the separate scalar DP baseline.

Form x86!, C++ AVX2 and LLVM IR use Myers. The scalar and Mk SIMD entries use Wagner-Fischer. These are local implementations, not a reproduction of the chart.

## Form x86! · all 64 mask pairs (Super Optimization search)

Main Form rows and batch runs use asymmetric horizontal encoding. This historical mask sweep reconstructs the old symmetric joint recurrence. (4, 4) here is the prior control, not the new default. See discovery/retest.py for matched comparisons.

Row = first mask, column = second mask. Each cell is a 51-call median with planned batches. (0, 0) is the original mask sequence, (0, 4) changes the second mask and (4, 4) changes both. The fastest sweep result is **not** an independent confirmation.

| First / second | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| 0 | 0.4384 | 0.4393 | 0.4392 | 0.4388 | 0.4241 | 0.4254 | 0.4387 | 0.4397 |
| 1 | 0.4382 | 0.4391 | 0.4390 | 0.4388 | 0.4249 | 0.4252 | 0.4391 | 0.4389 |
| 2 | 0.4377 | 0.4390 | 0.4387 | 0.4392 | 0.4244 | 0.4237 | 0.4379 | 0.4388 |
| 3 | 0.4387 | 0.4383 | 0.4396 | 0.4384 | 0.4240 | 0.4240 | 0.4385 | 0.4385 |
| 4 | 0.4287 | 0.4300 | 0.4299 | 0.4303 | 0.4157 | 0.4166 | 0.4289 | 0.4294 |
| 5 | 0.4288 | 0.4291 | 0.4296 | 0.4302 | 0.4164 | 0.4167 | 0.4293 | 0.4301 |
| 6 | 0.4369 | 0.4381 | 0.4376 | 0.4377 | 0.4233 | 0.4243 | 0.4368 | 0.4372 |
| 7 | 0.4370 | 0.4376 | 0.4372 | 0.4379 | 0.4226 | 0.4243 | 0.4371 | 0.4372 |

## Retests and batch runs

Each listed number is a separate 51-call median, in execution order within its row. Retests alternate the original, symmetric control and sweep winner. If the winner duplicates either, all repeats are retained.

| Form x86! | Median of medians | Every run (ms) |
|---|---:|---|
| (0, 0) | 0.4391 | 0.4391, 0.4393, 0.4383, 0.4383, 0.4391, 0.4390 |
| (4, 4) | 0.4159 | 0.4159, 0.4170, 0.4170, 0.4153, 0.4159, 0.4159, 0.4153, 0.4164, 0.4166, 0.4152, 0.4151, 0.4165 |
| fixed | 0.4206 | 0.3866, 0.3970, 0.4193, 0.4227, 0.4221, 0.4219 |
| planned | 0.2966 | 0.2720, 0.2796, 0.2967, 0.2966, 0.2967, 0.2968 |

## Combined ranking · every timed group

Repeats are measurements of the same kernel, not additional languages. Order is the timing group’s position in this session. CPU frequency and load can change between groups.

| Rank | Implementation / trial | Median ms | Calls | Order |
|---:|---|---:|---:|---:|
| 1 | Form x86! AVX2 Myers (Super Optimization) | 0.264923 | 33 | 26 |
| 2 | Form Sys AVX2 Myers (Super Optimization) | 0.265111 | 33 | 24 |
| 3 | Form asm! AVX2 Myers (Super Optimization) | 0.265160 | 33 | 25 |
| 4 | Form x86! planned batches · run 1 (Super Optimization) | 0.271971 | 51 | 28 |
| 5 | Form x86! planned batches · run 2 (Super Optimization) | 0.279551 | 51 | 29 |
| 6 | Form x86! planned batches · run 4 (Super Optimization) | 0.296615 | 51 | 33 |
| 7 | Form x86! planned batches · run 5 (Super Optimization) | 0.296675 | 51 | 36 |
| 8 | Form x86! planned batches · run 3 (Super Optimization) | 0.296709 | 51 | 32 |
| 9 | Form x86! planned batches · run 6 (Super Optimization) | 0.296780 | 51 | 37 |
| 10 | Form x86! fixed batches · run 1 (Super Optimization) | 0.386599 | 51 | 27 |
| 11 | Form x86! fixed batches · run 2 (Super Optimization) | 0.397000 | 51 | 30 |
| 12 | Form x86! (4, 4) · retest 11 | 0.415091 | 51 | 118 |
| 13 | Form x86! (4, 4) · retest 10 | 0.415220 | 51 | 117 |
| 14 | Form x86! (4, 4) · retest 4 | 0.415308 | 51 | 107 |
| 15 | Form x86! (4, 4) · retest 7 | 0.415335 | 51 | 112 |
| 16 | Form x86! (4, 4) · sweep | 0.415678 | 51 | 67 |
| 17 | Form x86! (4, 4) · retest 5 | 0.415857 | 51 | 110 |
| 18 | Form x86! (4, 4) · retest 1 | 0.415890 | 51 | 104 |
| 19 | Form x86! (4, 4) · retest 6 | 0.415916 | 51 | 111 |
| 20 | Form x86! (5, 4) · sweep | 0.416377 | 51 | 64 |
| 21 | Form x86! (4, 4) · retest 8 | 0.416417 | 51 | 113 |
| 22 | Form x86! (4, 4) · retest 12 | 0.416543 | 51 | 119 |
| 23 | Form x86! (4, 4) · retest 9 | 0.416612 | 51 | 116 |
| 24 | Form x86! (4, 5) · sweep | 0.416625 | 51 | 56 |
| 25 | Form x86! (5, 5) · sweep | 0.416707 | 51 | 82 |
| 26 | Form x86! (4, 4) · retest 2 | 0.416970 | 51 | 105 |
| 27 | Form x86! (4, 4) · retest 3 | 0.417019 | 51 | 106 |
| 28 | Form x86! fixed batches · run 3 (Super Optimization) | 0.419304 | 51 | 31 |
| 29 | Form x86! fixed batches · run 6 (Super Optimization) | 0.421908 | 51 | 38 |
| 30 | Form x86! fixed batches · run 5 (Super Optimization) | 0.422107 | 51 | 35 |
| 31 | Form x86! (7, 4) · sweep | 0.422603 | 51 | 84 |
| 32 | Form x86! fixed batches · run 4 (Super Optimization) | 0.422705 | 51 | 34 |
| 33 | Form x86! (6, 4) · sweep | 0.423336 | 51 | 49 |
| 34 | Form x86! (2, 5) · sweep | 0.423723 | 51 | 89 |
| 35 | Form x86! (3, 5) · sweep | 0.423958 | 51 | 58 |
| 36 | Form x86! (3, 4) · sweep | 0.424008 | 51 | 72 |
| 37 | Form x86! (0, 4) · sweep | 0.424058 | 51 | 75 |
| 38 | Form x86! (7, 5) · sweep | 0.424274 | 51 | 77 |
| 39 | Form x86! (6, 5) · sweep | 0.424340 | 51 | 95 |
| 40 | Form x86! (2, 4) · sweep | 0.424444 | 51 | 73 |
| 41 | Form x86! (1, 4) · sweep | 0.424926 | 51 | 48 |
| 42 | Form x86! (1, 5) · sweep | 0.425209 | 51 | 62 |
| 43 | Form x86! (0, 5) · sweep | 0.425376 | 51 | 100 |
| 44 | Form x86! (4, 0) · sweep | 0.428664 | 51 | 42 |
| 45 | Form x86! (5, 0) · sweep | 0.428830 | 51 | 74 |
| 46 | Form x86! (4, 6) · sweep | 0.428902 | 51 | 47 |
| 47 | Form x86! (5, 1) · sweep | 0.429084 | 51 | 55 |
| 48 | Form x86! (5, 6) · sweep | 0.429311 | 51 | 59 |
| 49 | Form x86! (4, 7) · sweep | 0.429413 | 51 | 43 |
| 50 | Form x86! (5, 2) · sweep | 0.429588 | 51 | 60 |
| 51 | Form x86! (4, 2) · sweep | 0.429871 | 51 | 91 |
| 52 | Form x86! (4, 1) · sweep | 0.430036 | 51 | 66 |
| 53 | Form x86! (5, 7) · sweep | 0.430132 | 51 | 80 |
| 54 | Form x86! (5, 3) · sweep | 0.430244 | 51 | 68 |
| 55 | Form x86! (4, 3) · sweep | 0.430287 | 51 | 90 |
| 56 | Form x86! (6, 6) · sweep | 0.436847 | 51 | 70 |
| 57 | Form x86! (6, 0) · sweep | 0.436865 | 51 | 53 |
| 58 | Form x86! (7, 0) · sweep | 0.436960 | 51 | 76 |
| 59 | Form x86! (7, 6) · sweep | 0.437091 | 51 | 97 |
| 60 | Form x86! (7, 7) · sweep | 0.437164 | 51 | 96 |
| 61 | Form x86! (7, 2) · sweep | 0.437232 | 51 | 51 |
| 62 | Form x86! (6, 7) · sweep | 0.437249 | 51 | 94 |
| 63 | Form x86! (7, 1) · sweep | 0.437601 | 51 | 71 |
| 64 | Form x86! (6, 2) · sweep | 0.437624 | 51 | 88 |
| 65 | Form x86! (6, 3) · sweep | 0.437672 | 51 | 83 |
| 66 | Form x86! (2, 0) · sweep | 0.437686 | 51 | 50 |
| 67 | Form x86! (7, 3) · sweep | 0.437859 | 51 | 46 |
| 68 | Form x86! (2, 6) · sweep | 0.437879 | 51 | 40 |
| 69 | Form x86! (6, 1) · sweep | 0.438068 | 51 | 99 |
| 70 | Form x86! (1, 0) · sweep | 0.438205 | 51 | 85 |
| 71 | Form x86! (0, 0) · retest 3 | 0.438289 | 51 | 109 |
| 72 | Form x86! (3, 1) · sweep | 0.438321 | 51 | 65 |
| 73 | Form x86! (0, 0) · retest 4 | 0.438338 | 51 | 114 |
| 74 | Form x86! (3, 3) · sweep | 0.438400 | 51 | 78 |
| 75 | Form x86! (0, 0) · sweep | 0.438419 | 51 | 79 |
| 76 | Form x86! (3, 7) · sweep | 0.438462 | 51 | 69 |
| 77 | Form x86! (3, 6) · sweep | 0.438523 | 51 | 41 |
| 78 | Form x86! (2, 2) · sweep | 0.438667 | 51 | 61 |
| 79 | Form x86! (0, 6) · sweep | 0.438674 | 51 | 102 |
| 80 | Form x86! (3, 0) · sweep | 0.438695 | 51 | 92 |
| 81 | Form x86! (1, 3) · sweep | 0.438756 | 51 | 44 |
| 82 | Form x86! (2, 7) · sweep | 0.438761 | 51 | 52 |
| 83 | Form x86! (0, 3) · sweep | 0.438833 | 51 | 87 |
| 84 | Form x86! (1, 7) · sweep | 0.438921 | 51 | 81 |
| 85 | Form x86! (2, 1) · sweep | 0.438982 | 51 | 101 |
| 86 | Form x86! (1, 2) · sweep | 0.439031 | 51 | 86 |
| 87 | Form x86! (0, 0) · retest 6 | 0.439045 | 51 | 120 |
| 88 | Form x86! (1, 1) · sweep | 0.439066 | 51 | 63 |
| 89 | Form x86! (1, 6) · sweep | 0.439087 | 51 | 45 |
| 90 | Form x86! (0, 0) · retest 1 | 0.439128 | 51 | 103 |
| 91 | Form x86! (0, 0) · retest 5 | 0.439147 | 51 | 115 |
| 92 | Form x86! (0, 2) · sweep | 0.439208 | 51 | 93 |
| 93 | Form x86! (2, 3) · sweep | 0.439241 | 51 | 54 |
| 94 | Form x86! (0, 0) · retest 2 | 0.439277 | 51 | 108 |
| 95 | Form x86! (0, 1) · sweep | 0.439306 | 51 | 57 |
| 96 | Form x86! (3, 2) · sweep | 0.439586 | 51 | 98 |
| 97 | Form x86! (0, 7) · sweep | 0.439685 | 51 | 39 |
| 98 | C++ AVX2 Myers | 1.003190 | 31 | 23 |
| 99 | Zig AVX2 Myers | 1.195620 | 3 | 1 |
| 100 | LLVM IR | 1.360690 | 3 | 2 |
| 101 | Rust (edlib) | 2.243990 | 33 | 18 |
| 102 | Mk SIMD | 9.870883 | 3 | 4 |
| 103 | ObjC | 31.281406 | 3 | 13 |
| 104 | Mk scalar | 59.561596 | 3 | 3 |
| 105 | scalar x86-64 | 65.242700 | 5 | 20 |
| 106 | C++ scalar | 65.854600 | 5 | 19 |
| 107 | Swift | 68.045116 | 3 | 6 |
| 108 | C | 73.084727 | 3 | 5 |
| 109 | Go | 96.238005 | 3 | 12 |
| 110 | Zig | 105.087901 | 3 | 7 |
| 111 | Form asm! | 106.564000 | 5 | 22 |
| 112 | Form Sys | 108.173000 | 5 | 21 |
| 113 | Deno | 140.555951 | 3 | 9 |
| 114 | Bun | 144.704468 | 3 | 10 |
| 115 | Bun compiled | 145.436113 | 3 | 11 |
| 116 | Node | 211.053370 | 3 | 8 |
| 117 | PHP JIT | 914.599826 | 3 | 15 |
| 118 | PHP | 2280.304058 | 3 | 14 |
| 119 | Ruby | 3934.988166 | 3 | 17 |
| 120 | Python | 5434.483117 | 3 | 16 |

History session: `4aa13f00fd3b4f93b7af017b80e58ec2`. GPU screening time is excluded because it does not compute edit distances.
