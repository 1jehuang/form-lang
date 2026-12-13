# Levenshtein · all runs

Intel(R) Core(TM) Ultra X9 388H · CPU 3 · 72 words · 2,556 pairs · checksum 554,324

25 main entries + 64 mask trials + 18 retests + 12 batch runs = **119 timed groups**. Times in ms. Lower is better.

## Main leaderboard

| Rank | Implementation | Median ms |
|---:|---|---:|
| 1 | Form Sys AVX2 Myers | 0.7501 |
| 2 | Form asm! AVX2 Myers | 0.7530 |
| 3 | Form x86! AVX2 Myers | 0.7531 |
| 4 | C++ AVX2 Myers | 1.2150 |
| 5 | LLVM IR | 1.4958 |
| 6 | Mk SIMD | 11.8258 |
| 7 | ObjC | 36.9294 |
| 8 | Rust | 67.3659 |
| 9 | Mk scalar | 71.1093 |
| 10 | Swift | 77.1146 |
| 11 | scalar x86-64 | 80.1101 |
| 12 | C++ scalar | 88.1409 |
| 13 | C | 91.5410 |
| 14 | Go | 120.1055 |
| 15 | Zig | 131.5751 |
| 16 | Form asm! | 140.5360 |
| 17 | Form Sys | 141.9960 |
| 18 | Bun | 174.4265 |
| 19 | Bun compiled | 174.9489 |
| 20 | Deno | 180.7865 |
| 21 | Node | 275.6803 |
| 22 | PHP JIT | 1019.3344 |
| 23 | PHP | 2559.6268 |
| 24 | Ruby | 4935.6583 |
| 25 | Python | 7307.7041 |
| — | Blood | no public compiler found |
| — | ASM AVX-512 | AVX-512F unavailable |

All three Form AVX2 rows use byte-identical Myers loops and the same batch planner. Each median covers 33 interleaved calls. The plain Sys and asm! rows are the original scalar dynamic programs.

Form x86!, C++ AVX2 and LLVM IR use Myers. The scalar and Mk SIMD entries use Wagner-Fischer. These are local implementations, not a reproduction of the chart.

## Form x86! · all 64 mask pairs

Row = first mask, column = second mask. Each cell is a 51-call median with planned batches. (0, 0) is the original mask sequence, (0, 4) changes the second mask and (4, 4) changes both. The fastest sweep result is **not** an independent confirmation.

| First / second | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| 0 | 1.0022 | 1.0717 | 1.0814 | 1.0071 | 0.8763 | 0.8836 | 0.9279 | 0.9248 |
| 1 | 1.0915 | 1.0017 | 1.0027 | 1.0110 | 0.9443 | 0.9441 | 0.9279 | 1.0857 |
| 2 | 1.0006 | 0.9233 | 1.0030 | 0.9978 | 0.8793 | 1.0229 | 0.9309 | 0.9294 |
| 3 | 1.0823 | 1.0002 | 0.9330 | 1.0006 | 1.0284 | 0.9459 | 0.8394 | 0.9983 |
| 4 | 0.8748 | 0.8762 | 1.0207 | 0.9496 | 0.9021 | 0.9761 | 0.8743 | 0.8756 |
| 5 | 0.8837 | 0.9448 | 0.9423 | 0.9381 | 0.8975 | 0.9705 | 0.9431 | 1.0229 |
| 6 | 0.9306 | 0.8870 | 1.0307 | 1.0853 | 0.8791 | 0.9460 | 1.0064 | 1.0009 |
| 7 | 0.9295 | 1.0038 | 0.9499 | 0.9338 | 1.0334 | 0.8851 | 0.9383 | 0.9277 |

## Retests and batch runs

Each listed number is a separate 51-call median, in execution order within its row. Retests alternate the original, current and sweep winner. If the winner duplicates either, all repeats are retained. Batch runs use both optimized masks.

| Form x86! | Median of medians | Every run (ms) |
|---|---:|---|
| (0, 0) | 0.9686 | 0.9253, 0.9383, 1.0014, 0.9290, 0.9989, 1.0014 |
| (4, 4) | 0.8710 | 0.8316, 0.8483, 0.8367, 0.8976, 0.8937, 0.9002 |
| (3, 6) | 0.9998 | 0.9277, 0.9317, 1.0097, 0.9977, 1.0019, 1.0031 |
| fixed | 0.9783 | 1.0560, 0.9801, 0.9751, 0.9765, 0.9779, 0.9788 |
| planned | 0.8366 | 0.9019, 0.8914, 0.8359, 0.8374, 0.8349, 0.8354 |

## Combined ranking · every timed group

Repeats are measurements of the same kernel, not additional languages. Order is the timing group’s position in this session. CPU frequency and load can change between groups.

| Rank | Implementation / trial | Median ms | Calls | Order |
|---:|---|---:|---:|---:|
| 1 | Form Sys AVX2 Myers | 0.750059 | 33 | 23 |
| 2 | Form asm! AVX2 Myers | 0.752986 | 33 | 24 |
| 3 | Form x86! AVX2 Myers | 0.753070 | 33 | 25 |
| 4 | Form x86! (4, 4) · retest 1 | 0.831596 | 51 | 103 |
| 5 | Form x86! planned batches · run 5 | 0.834893 | 51 | 35 |
| 6 | Form x86! planned batches · run 6 | 0.835420 | 51 | 36 |
| 7 | Form x86! planned batches · run 3 | 0.835871 | 51 | 31 |
| 8 | Form x86! (4, 4) · retest 3 | 0.836673 | 51 | 109 |
| 9 | Form x86! planned batches · run 4 | 0.837381 | 51 | 32 |
| 10 | Form x86! (3, 6) · sweep | 0.839393 | 51 | 40 |
| 11 | Form x86! (4, 4) · retest 2 | 0.848336 | 51 | 106 |
| 12 | Form x86! (4, 6) · sweep | 0.874314 | 51 | 46 |
| 13 | Form x86! (4, 0) · sweep | 0.874846 | 51 | 41 |
| 14 | Form x86! (4, 7) · sweep | 0.875610 | 51 | 42 |
| 15 | Form x86! (4, 1) · sweep | 0.876241 | 51 | 65 |
| 16 | Form x86! (0, 4) · sweep | 0.876292 | 51 | 74 |
| 17 | Form x86! (6, 4) · sweep | 0.879110 | 51 | 48 |
| 18 | Form x86! (2, 4) · sweep | 0.879277 | 51 | 72 |
| 19 | Form x86! (0, 5) · sweep | 0.883564 | 51 | 99 |
| 20 | Form x86! (5, 0) · sweep | 0.883701 | 51 | 73 |
| 21 | Form x86! (7, 5) · sweep | 0.885053 | 51 | 76 |
| 22 | Form x86! (6, 1) · sweep | 0.886964 | 51 | 98 |
| 23 | Form x86! planned batches · run 2 | 0.891390 | 51 | 28 |
| 24 | Form x86! (4, 4) · retest 5 | 0.893657 | 51 | 115 |
| 25 | Form x86! (5, 4) · sweep | 0.897466 | 51 | 63 |
| 26 | Form x86! (4, 4) · retest 4 | 0.897553 | 51 | 112 |
| 27 | Form x86! (4, 4) · retest 6 | 0.900170 | 51 | 118 |
| 28 | Form x86! planned batches · run 1 | 0.901922 | 51 | 27 |
| 29 | Form x86! (4, 4) · sweep | 0.902081 | 51 | 66 |
| 30 | Form x86! (2, 1) · sweep | 0.923318 | 51 | 100 |
| 31 | Form x86! (0, 7) · sweep | 0.924813 | 51 | 38 |
| 32 | Form x86! (0, 0) · retest 1 | 0.925301 | 51 | 102 |
| 33 | Form x86! (3, 6) · retest 1 | 0.927655 | 51 | 104 |
| 34 | Form x86! (7, 7) · sweep | 0.927700 | 51 | 95 |
| 35 | Form x86! (1, 6) · sweep | 0.927874 | 51 | 44 |
| 36 | Form x86! (0, 6) · sweep | 0.927926 | 51 | 101 |
| 37 | Form x86! (0, 0) · retest 4 | 0.929013 | 51 | 113 |
| 38 | Form x86! (2, 7) · sweep | 0.929386 | 51 | 51 |
| 39 | Form x86! (7, 0) · sweep | 0.929543 | 51 | 75 |
| 40 | Form x86! (6, 0) · sweep | 0.930596 | 51 | 52 |
| 41 | Form x86! (2, 6) · sweep | 0.930866 | 51 | 39 |
| 42 | Form x86! (3, 6) · retest 2 | 0.931674 | 51 | 105 |
| 43 | Form x86! (3, 2) · sweep | 0.933044 | 51 | 97 |
| 44 | Form x86! (7, 3) · sweep | 0.933823 | 51 | 45 |
| 45 | Form x86! (5, 3) · sweep | 0.938065 | 51 | 67 |
| 46 | Form x86! (0, 0) · retest 2 | 0.938332 | 51 | 107 |
| 47 | Form x86! (7, 6) · sweep | 0.938343 | 51 | 96 |
| 48 | Form x86! (5, 2) · sweep | 0.942301 | 51 | 59 |
| 49 | Form x86! (5, 6) · sweep | 0.943102 | 51 | 58 |
| 50 | Form x86! (1, 5) · sweep | 0.944073 | 51 | 61 |
| 51 | Form x86! (1, 4) · sweep | 0.944334 | 51 | 47 |
| 52 | Form x86! (5, 1) · sweep | 0.944768 | 51 | 54 |
| 53 | Form x86! (3, 5) · sweep | 0.945915 | 51 | 57 |
| 54 | Form x86! (6, 5) · sweep | 0.946047 | 51 | 94 |
| 55 | Form x86! (4, 3) · sweep | 0.949577 | 51 | 89 |
| 56 | Form x86! (7, 2) · sweep | 0.949931 | 51 | 50 |
| 57 | Form x86! (5, 5) · sweep | 0.970457 | 51 | 81 |
| 58 | Form x86! fixed batches · run 3 | 0.975148 | 51 | 30 |
| 59 | Form x86! (4, 5) · sweep | 0.976136 | 51 | 55 |
| 60 | Form x86! fixed batches · run 4 | 0.976490 | 51 | 33 |
| 61 | Form x86! fixed batches · run 5 | 0.977868 | 51 | 34 |
| 62 | Form x86! fixed batches · run 6 | 0.978788 | 51 | 37 |
| 63 | Form x86! fixed batches · run 2 | 0.980113 | 51 | 29 |
| 64 | Form x86! (3, 6) · retest 4 | 0.997724 | 51 | 111 |
| 65 | Form x86! (2, 3) · sweep | 0.997785 | 51 | 53 |
| 66 | Form x86! (3, 7) · sweep | 0.998340 | 51 | 68 |
| 67 | Form x86! (0, 0) · retest 5 | 0.998893 | 51 | 114 |
| 68 | Form x86! (3, 1) · sweep | 1.000230 | 51 | 64 |
| 69 | Form x86! (2, 0) · sweep | 1.000570 | 51 | 49 |
| 70 | Form x86! (3, 3) · sweep | 1.000610 | 51 | 77 |
| 71 | Form x86! (6, 7) · sweep | 1.000930 | 51 | 93 |
| 72 | Form x86! (0, 0) · retest 6 | 1.001390 | 51 | 119 |
| 73 | Form x86! (0, 0) · retest 3 | 1.001430 | 51 | 108 |
| 74 | Form x86! (1, 1) · sweep | 1.001660 | 51 | 62 |
| 75 | Form x86! (3, 6) · retest 5 | 1.001950 | 51 | 116 |
| 76 | Form x86! (0, 0) · sweep | 1.002240 | 51 | 78 |
| 77 | Form x86! (1, 2) · sweep | 1.002710 | 51 | 85 |
| 78 | Form x86! (2, 2) · sweep | 1.002960 | 51 | 60 |
| 79 | Form x86! (3, 6) · retest 6 | 1.003080 | 51 | 117 |
| 80 | Form x86! (7, 1) · sweep | 1.003820 | 51 | 70 |
| 81 | Form x86! (6, 6) · sweep | 1.006380 | 51 | 69 |
| 82 | Form x86! (0, 3) · sweep | 1.007110 | 51 | 86 |
| 83 | Form x86! (3, 6) · retest 3 | 1.009680 | 51 | 110 |
| 84 | Form x86! (1, 3) · sweep | 1.011040 | 51 | 43 |
| 85 | Form x86! (4, 2) · sweep | 1.020730 | 51 | 90 |
| 86 | Form x86! (5, 7) · sweep | 1.022880 | 51 | 79 |
| 87 | Form x86! (2, 5) · sweep | 1.022920 | 51 | 88 |
| 88 | Form x86! (3, 4) · sweep | 1.028430 | 51 | 71 |
| 89 | Form x86! (6, 2) · sweep | 1.030680 | 51 | 87 |
| 90 | Form x86! (7, 4) · sweep | 1.033430 | 51 | 83 |
| 91 | Form x86! fixed batches · run 1 | 1.055970 | 51 | 26 |
| 92 | Form x86! (0, 1) · sweep | 1.071700 | 51 | 56 |
| 93 | Form x86! (0, 2) · sweep | 1.081350 | 51 | 92 |
| 94 | Form x86! (3, 0) · sweep | 1.082340 | 51 | 91 |
| 95 | Form x86! (6, 3) · sweep | 1.085320 | 51 | 82 |
| 96 | Form x86! (1, 7) · sweep | 1.085650 | 51 | 80 |
| 97 | Form x86! (1, 0) · sweep | 1.091500 | 51 | 84 |
| 98 | C++ AVX2 Myers | 1.215030 | 31 | 22 |
| 99 | LLVM IR | 1.495830 | 3 | 1 |
| 100 | Mk SIMD | 11.825831 | 3 | 3 |
| 101 | ObjC | 36.929412 | 3 | 13 |
| 102 | Rust | 67.365911 | 3 | 5 |
| 103 | Mk scalar | 71.109251 | 3 | 2 |
| 104 | Swift | 77.114570 | 3 | 6 |
| 105 | scalar x86-64 | 80.110100 | 5 | 19 |
| 106 | C++ scalar | 88.140900 | 5 | 18 |
| 107 | C | 91.540990 | 3 | 4 |
| 108 | Go | 120.105488 | 3 | 12 |
| 109 | Zig | 131.575111 | 3 | 7 |
| 110 | Form asm! | 140.536000 | 5 | 21 |
| 111 | Form Sys | 141.996000 | 5 | 20 |
| 112 | Bun | 174.426471 | 3 | 10 |
| 113 | Bun compiled | 174.948925 | 3 | 11 |
| 114 | Deno | 180.786451 | 3 | 9 |
| 115 | Node | 275.680268 | 3 | 8 |
| 116 | PHP JIT | 1019.334358 | 3 | 15 |
| 117 | PHP | 2559.626810 | 3 | 14 |
| 118 | Ruby | 4935.658318 | 3 | 17 |
| 119 | Python | 7307.704082 | 3 | 16 |

History session: `200521dc72134f8eb509501a919921b2`. GPU screening time is excluded because it does not compute edit distances.
