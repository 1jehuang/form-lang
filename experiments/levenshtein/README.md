# Form Levenshtein: scalar and SIMD surfaces

From the checkout root on x86-64 Linux with AVX2, POPCNT, Lean/Lake, GCC and binutils:

```sh
rev=48fce55eef1aab3d88cbc969ae0824d6fca31fcc
for file in levenshtein-words.txt input.txt; do
  curl -fsSL "https://raw.githubusercontent.com/bddicken/languages/$rev/levenshtein/$file" -o "$file"
  taskset -c 3 experiments/levenshtein/run.sh "$file"
done
```

Pick an available core instead of 3 as necessary. The runner also accepts a
custom file with at least two whitespace-separated byte strings. Use benchmark-sized
inputs (lengths and distances fit `int`, pair lists and scratch fit in memory).

These are **local unrestricted** comparisons. Neither fixture is confirmed to be
the social-media chart input. The pinned upstream `levenshtein/README.md`
requires Wagner-Fischer and prescribes allocation behavior. The Myers entries
are not submissions under those rules. We treat the legacy `input.txt` as 88
words and compute each unordered pair once, not two ordered calls.

## Resource gaps

Run `taskset -c 3 experiments/levenshtein/run.sh FILE --gap` for a Markdown
[resource report](gap/REPORT.md) with per-kernel dispatch accounting, Lean
capacity bounds and separate timings. See the [assumptions](gap/README.md)
before interpreting the gap. It does not bound wall-clock savings.

## Interleaving unequal lengths

[Staggered sweeps](stagger/README.md) run the common prefixes of four texts
together, then stop each stream at its own length. Use `--stagger` for a
matched comparison. [Substitution-budget probes](budget/README.md) were
slower and are kept outside the main driver.

## Same Myers kernel through three surfaces

The normal run keeps both scalar rows and benchmarks three separately linked
Myers implementations. `Sys AVX2 Myers` stages typed operations using `Sys.fresh`
and a vector instruction buffer. `asm! simd` specifies vector registers explicitly.
Both use the experimental four-lane `UInt64` ISA in
`FormLang/Experiments/MyersSimd.lean`, including wrapping addition, bitwise ops,
logical shifts, table lookups and carry I/O. It has its own interpreter and
AVX2 lowering. This does not change the semantics or instruction set of the
production scalar ISA. `x86!` still emits Intel syntax independently.

`same_vector_code` proves the two portable loops identical for every combination
of paired, first and last. `run.sh` checks both assembled `.text` sections against
`x86!` with `objcopy` and `cmp` before linking. The shared C++ driver rotates
which kernel runs first across 33 rounds and checks every pair after every call.
Timing differences between the three are not evidence of surface overhead.
This is not an end-to-end proof of the algorithm or of the assembly backend.

```sh
lake build FormLang.Experiments.MyersFused
scripts/check-proof.py FormLang/Experiments/MyersSimd.lean
lake env lean --run experiments/levenshtein/CheckSimd.lean
```

See the [full comparison](matrix/ALL-RUNS.md) for the current timed session.

### Sliding left boundary

[The mirrored cut](left_boundary/README.md) reuses the raw carry bits from
columns being dropped. The driver can safely advance the left edge up to four
times per block. `--slide` isolates this change; the gap trace also reports the
additional scan traffic outside the assembly kernels.

### Score-driven frontier

On the long equal-length groups, the driver uses completed block scores
as a lower bound for subsequent off-diagonal exits. See the [proof and
measurements](frontier/README.md). Use `--frontier` for a matched control.

### Exact diagonal corridor

[Mixed-length batches](skew/README.md) use separate provably safe left and right margins.

The [corridor](band/README.md) escapes the full-sweep assumption. Equal-length
suffixes use a [checked trial radius](adaptive/README.md) and fall back to the
fixed safe interval if needed. On the 72-word input this cuts the nine-word
work from 81,000 to 60,480 vector steps. The old
full-sweep lower bound is not a bound on this algorithm. Use `--corridor` for
the paired comparison and `--gap` for the two separately traced paths.

### Alphabet-based exact shortcut

[The new certificate](weighted/README.md) replaces some short-pattern sweeps
with a greedy SIMD scan. It treats out-of-alphabet bytes as paid substitutions
and accepts only complete alignments that attain a proven lower bound. See
`--alphabet` for the matched control. This skips 6,750 Myers steps on 72 words.

### Overlapping profile windows

For a long nine-word suffix, three parallel texts each read a different
four-lane window into the same six pattern lanes. This covers every pair
once in nine vector sweeps per block instead of twelve. The shared driver
selects a SIMD profile builder for compact alphabets. See [packing controls](packing/README.md)
and [register, carry and scheduling trials](tuning/README.md). The cover is
used by all three Form surfaces, not the independent language baselines.

### Cascaded carry search

[Final-block carry parity](cascade/README.md) saves one vector operation in
nonfused final blocks on all three surfaces. The alternative deferred second
scan did not improve measured cycles. Earlier leaderboard numbers predate this change.

### Counter-guided register fusion

The shared [fused lowering](../../FormLang/Experiments/MyersFused.lean) keeps
2–5 consecutive pattern blocks of one text in registers, with a direct
carry handoff. See [measured counter and scheduling trials](tuning/README.md),
[the fusion controls](fusion/README.md) and [byte lanes and layout](layout/README.md).
The 32-lane byte kernel helped synthetic short words but neither target fixture
had enough short words to use it. We kept the existing profile layout.

### GPU-discovered asymmetric state encoding

The [representation search](discovery/README.md) found that the two edge
orientations can use different two-bit codes. This is now the default for
Form. It reduced matched CPU 1 times by 9.6% and 8.5%. The joint update below
is the previous control, not the current horizontal encoding.

### Optimization sweep: what helped

* **Joint update (previous default).** [The two horizontal masks](joint/README.md)
  reuse `Eq & Pv` and the lane sum instead of materializing `Xh`. This keeps
  eight operations but shortens both dependency chains. [Lean checks the
  Boolean identity](../../FormLang/Experiments/MyersJoint.lean) for arbitrary
  256-bit vectors, not assembly execution or cycle counts. The old mask
  sweep below predates this change. The symmetric control uses pair `(4,4)`, but
  its first mask now takes `Pv | Eq`, the sum, and `Mv` as inputs.
* **Symmetry.** [Cyclic profile reuse](symmetry/README.md) saved about 5% on
  88 words but cost about 21% on 72. The smaller group loses four-stream
  parallelism. The driver now selects the ring only for long suffixes of
  25 or 33 equal-length words. See the [exact bounds](symmetry/README.md#optimality-certificates).
* **Alternative representation.** [Memoized tiles](representation/README.md)
  were exact, but more than 80% of the 8×8 lookups missed. These are work
  counts rather than an elapsed-time comparison.
* **Cross-pair reuse.** `python3 experiments/levenshtein/reuse.py levenshtein-words.txt input.txt`
  counts text transitions after the repeated-byte shortcut. Even choosing
  between forward and reversed tries per batch, with all unmatchable bytes
  collapsed, saves just 468/211,613 (0.22%) and 705/1,015,613 (0.07%)
  transitions before charging for indexing or restoring states.
* **[Multicore](parallel/README.md)** uses its own warmed OpenMP scheduler and
  separate controls. Its timings never enter the single-thread rankings.

### Hybrid: count repeated bytes before batching

For `n` copies of byte `a` and any byte string `s`, the exact distance is
`max(n, len(s)) - min(n, count(a, s))`. For example, `aaaa` against `aba`
costs two edits: substitute once and delete once. The byte-count formula
and symmetry are proved by induction from the unit-cost edit recurrence in
[MyersUnary.lean](../../FormLang/Experiments/MyersUnary.lean). The proof
does not cover the C++ implementation, dispatch or machine instructions.

The shared C++ driver extracts repeated-byte words, builds a histogram once
per remaining word, and handles pairs of repeated-byte words directly. It
packs the other words into Form SIMD batches and scatters their results back
into the original triangle. Detection, counting, copying and output assembly
are timed. This avoids 1,521 of 2,556 pair computations on the 72-word input
and 1,937 of 3,828 on the 88-word input. The skipped pairs are relatively
cheap, so the runtime savings are smaller than the fraction of pairs removed.
The C++ and LLVM comparison rows do not use this shortcut.

`taskset -c 1 experiments/levenshtein/run.sh FILE --hybrid` runs the three
methods in forward and reverse order three times. Median of six 51-call
medians in the final CPU 1 comparison, in milliseconds:

| Words | Myers | Count + Myers | Count + subsequence + Myers | Count savings vs Myers |
|---|---:|---:|---:|---:|
| 72 | 0.4747 | 0.4103 | 0.4106 | 13.6% |
| 88 | 2.1187 | 1.9774 | 2.0380 | 6.7% |

The third method probes narrow batches when the text is at least 24 times
the longest pattern length. Only if **all** required patterns are subsequences
can the whole vector be skipped and each answer replaced by the length
difference (also proved in `MyersUnary.lean`). This did not reliably improve
on counting alone, so only `--hybrid` uses that probe. The separate `--lanes`
and `--streams` controls still isolate their original Myers-only comparisons.

Run `scripts/check-proof.py FormLang/Experiments/MyersUnary.lean` to check
the mathematical results.

### Four simultaneous text streams

The fourth text uses YMM7/8 for its live state. All four streams store raw
YMM6/5 masks and extract their high bits after loading the next block.
All surfaces share this final lowering and fall back to three, two or one
stream when fewer equal-length texts remain. `--quads` compares the three-
and four-stream limits with the same hybrid shortcut and planner, in three
ABBA blocks of 51-call medians. CPU 1 median of the six medians per side:

| Words | Three streams | Four streams | Time saved |
|---|---:|---:|---:|
| 72 | 0.4631 ms | 0.4377 ms | 5.5% |
| 88 | 1.9071 ms | 1.7627 ms | 7.6% |

The CPU 3 paired test saved 3.4%, but the full CPU 3 matrix did not beat
the prior 0.4347 ms record. Compare within a session. Packing the carries
into one vector did not consistently improve both inputs, so the full
two-vector representation remains in use.

### Three simultaneous text streams

For three consecutive texts of equal length, the Form driver interleaves
three independent Myers states per pattern vector. The third state occupies
YMM11/12. Carry slots alternate in text order, including on the last block.
Two or one text left in a length group use the prior paired or single loops.
All three surfaces share this final assembly expansion. The portable interpreter
and `same_vector_code` do not model the expansion. Differential tests and
byte comparisons check it, not an end-to-end proof.

`taskset -c 1 experiments/levenshtein/run.sh FILE --streams` compares up to
two versus up to three streams in ABBA order, three repetitions. Median of
six 51-call medians on CPU 1 (ms):

| Words | Two streams | Three streams | Time saved |
|---|---:|---:|---:|
| 72 | 0.6159 | 0.5361 | 13.0% |
| 88 | 2.5444 | 2.1932 | 13.8% |

A separate 72-word retest measured 0.6824 vs 0.5939 ms. Compare within a
run, not across CPU frequencies. The first adaptive-lane report used x86!
short functions for all surfaces despite byte-identical assembly. Starting
with `0a1cfa5` each surface calls its own short functions. A compile-time
check now rejects shared function pointers in corresponding dispatch slots.

### Adaptive lanes and search throughput

The Form planner now considers up to 16 patterns per vector. For groups of
9–16 the longest must fit 16 bits, and for 5–8 it must fit 32 bits. These
single-block specializations change the packed adds and the shift that seeds
one in every lane. Four or fewer patterns retain the original 64-bit code,
including carry propagation across blocks. The shared driver widens final
scores to `int`, even for long texts. The C++ intrinsics control keeps its
four-lane planner. The narrow lowering is tested against scalar DP and by
comparing all three text sections, not covered by the `UInt64` interpreter.

`taskset -c 1 experiments/levenshtein/run.sh FILE --lanes` alternates the
64-bit planner and adaptive planner in ABBA order three times. Median of six
51-call medians per configuration, with the same aligned buffers:

| Words | 64-bit only | Adaptive | Time saved |
|---:|---:|---:|---:|
| 72 | 0.5623 ms | 0.4930 ms | 12.3% |
| 88 | 2.0992 ms | 1.9474 ms | 7.2% |

The mask search now assembles all 64 kernels into one executable. One worker
computes the scalar reference once, checks every candidate on edge cases,
then checks every measured output against the reference. It still times 51
calls per group, with 64 sweep groups and 18 retests. CPU 1 wall time for
the entire `uv run --script` command on 72 words was 46.526 s before, 8.169 s
after batching, and 8.506 s with adaptive lanes and expanded tests. These are
single observations including preparation, not GPU kernel times or a speedup
of the edit-distance algorithm itself.

## Historical scalar and native medians in ms

Core Ultra X9 388H, CPU 3, g++ -O3 -mavx2 -mpopcnt, one thread:

| Kernel | 72 words | 88 words |
|---|---:|---:|
| C++ scalar DP | 102.96 | 512.37 |
| Sys | 171.99 | 874.88 |
| asm! | 167.39 | 795.02 |
| C++ AVX2 Myers | 1.67 | 7.01 |
| x86! AVX2 Myers | 1.19 | 4.77 |

One warmup per implementation, then 5 scalar or 31 vector samples in fixed
order. Input parsing and stable length sorting are outside timing. Each timed
call constructs the full triangular output, including scratch allocation,
pattern conversion or profile construction, and pair traversal in C++. Every
output is compared outside timing with the scalar DP reference, not just the
sum (2,556 pairs sum to 554,324 and 3,828 sum to 1,454,164). Startup tests also
exercise empty, duplicate, binary and multi-block inputs and partial batches.

`FormLang/Experiments/Levenshtein.lean` emits the hot loops. `same_code` proves
that Sys and asm! produce identical portable row instructions. Both go through
`Backend.X64.object`. Timing differences between them are not evidence of a
surface overhead. Neither algorithm correctness nor native equivalence is proved.

The experimental `x86!` macro renders Intel syntax directly for the assembler,
not the portable ISA. The native and C++ intrinsics variants both run Myers on
four patterns per vector, carrying horizontal differences across 64-bit blocks.
The native version additionally interleaves two equal-length texts when possible
so the processor can overlap independent chains. This compares implementations,
not language speed. The C++ baseline is local, not the chart's source.

## Mask superoptimization (after the timings above)

```sh
scripts/check-proof.py FormLang/Experiments/MyersOpt.lean
taskset -c 1 uv run --script experiments/levenshtein/search.py levenshtein-words.txt
```

The search requires an OpenCL GPU and its installed driver. `uv` supplies
PyOpenCL and NumPy. `masks.cl` screens 62,500 three-gate chains in parallel
(100 first gates × 25 accumulator choices twice). No CPU fallback. On an
Intel Arc B390, the kernel took 23.3 µs in one run. A separate parity check
returned the same eight survivors in the same order as the previous Python
search. Including OpenCL setup, that check took 279 ms versus 4.8 ms for
Python alone. This small search is startup limited. Only candidate screening
runs on GPU. CPU execution is necessary to rank actual AVX2 code, and the
normal benchmark has no GPU dependency. Current timings include batch planning,
unlike the historical fixed-width mask comparison below.

At two sites `stepBlock` needs `c | ~(a | b)`. Lean excludes every two-gate
straight-line solution from AND, OR, XOR and ANDNOT with arbitrary operand
reuse, inputs a/b/c and free zero/ones. It checks eight three-gate witnesses
on 256-bit vectors. This is a tight bound **per isolated expression** with
independent operands, not for shared intermediates, other opcodes, the whole
algorithm, machine code or execution time.

The search enumerates nonredundant three-step accumulator chains modulo
commutative operand order and tests all 8 × 8 combinations against scalar DP.
The old `(0,0)` waited for b before OR and NOT. `(4,4)` computes NOT a
independently, then ANDNOT b with that result, then OR c. Both take three
instructions, but the new chain has only two operations dependent on b.

The preliminary sweep on a busy CPU 3 selected `(0,4)`. Retesting on CPU 1
with the pinned 72-word input, in order baseline/current/selected then reverse,
three times, gave median-of-six medians (51 calls each) of 1.181/1.012/1.034 ms.
We use `(4,4)`. Expect timing noise, especially between the two contenders.
The normal run on CPU 1 measured 1.037 ms vs 1.648 ms for local C++ AVX2.

## Native Form Xe3 mask experiment

Run `uv run --script experiments/levenshtein/xe_masks.py` from the repository
root on the Arc B390 (tested with intel-compute-runtime 26.40.40196.8-1 and
intel-graphics-compiler 1:2.42.6-1). This is a separate comparison, not a
replacement for the portable OpenCL screening in `search.py`.

`FormLang/Experiments/XeMasks.lean` generates Intel SIMD16 assembly for ID
decoding, truth-table selection, three Boolean operations and canonicalization.
`xe!` names native arithmetic instructions and physical registers. Intel's
`ocloc` still provides entry, global IDs, the byte store and exit from
`xe_shell.cl`. Its placeholder calculation is removed before assembly. The
runner checks the disassembled shell and metadata hashes first: a different
compiler layout requires ABI review. PyOpenCL loads the resulting device
binary, with no embedded intermediate representation. Xh remains OpenCL C.

After ten warmups, each of 100 alternating trials per version checks all
62,500 bytes against the expected eight hits, with a fresh sentinel fill.
Kernel-only event medians on this device (µs), excluding setup and readback:

| Trial | OpenCL C | Form Xe3 |
|---|---:|---:|
| Conditional lookup, 102 body instructions | 5.364 | 5.937 |
| Packed lookup, 84 body instructions | 5.104 | 5.416 |

The timings are short and clock-sensitive. The packed pass reduced instruction
count but did not beat its paired OpenCL control. Output parity is tested,
not a proof of Xe3 instruction semantics or a Levenshtein benchmark timing.

### Superoptimizing the Xe3 evaluator

Append `--tune` to the command above for the 96-way search. Each label encodes
`predicated-fused-reverse-schedule-stride`. Try predicated Boolean arithmetic
versus selects, a fused multiply-add versus separate remainder operations,
forward versus backward gate choices, three lookup orders (serial, grouped
shifts, reversed), and four register strides modulo 32 (1, 3, 5, 15). All
variants omit the unreachable fifth operation of the first gate. They do not
change the shell, work size or the 62,500 candidate encodings.

The runner shuffles the order, reverses it on alternate trials, and checks
every output byte on every launch. After ten warmups, it ranks 30 event
samples per kernel and retests the top four against both controls with 200
fresh samples each. The selected `true-true-false-1-5` tied two others in
the first retest. Rankings among close variants changed on another sweep.

Without `--tune`, five separate blocks compare the selected kernel to both
controls (ten warmups and 100 measurements per kernel per block). Median of
block medians in the independent run at `4cefbab`:

| Mask evaluator | Body instructions | Kernel µs |
|---|---:|---:|
| Form Xe3 tuned | 65 | 4.375 |
| OpenCL C | not counted | 4.895 |
| Form Xe3 packed | 84 | 5.208 |

The tuned kernel took 10.6% less time than OpenCL and 16.0% less than packed
Form in that run. These are GPU event times, not end-to-end search savings.
The native shell build alone costs more than a single screening launch, so
`search.py` retains its portable path. See [the log](history.jsonl) for samples.
