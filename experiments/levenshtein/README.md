# Benchmark byte Levenshtein distance

[Local leaderboard](matrix/ALL-RUNS.md) · [Matrix, practice and multicore runs](matrix/README.md) · [Resource bounds and traces](gap/README.md)

These are unrestricted implementation comparisons, not language rankings or
submissions under the upstream Wagner-Fischer and allocation rules. Neither
fixture is confirmed as the original chart input. For shipped interfaces and
native proof scope see [Levenshtein release](../../docs/LEVENSHTEIN-RELEASE.md)
and the [Lean reference](../../docs/LEAN-REFERENCE.md).

## Run and check

From the checkout root use Bash on x86-64 Linux with AVX2, POPCNT, Lean/Lake,
GCC (C++20), GNU binutils, Python 3.10+, Git, curl and taskset. Choose an allowed
CPU and unused fixture paths. The normal benchmark needs no GPU.

```bash
p=experiments/levenshtein
rev=48fce55eef1aab3d88cbc969ae0824d6fca31fcc
files=(levenshtein-words.txt input.txt)
for file in "${files[@]}"; do
  curl -fsSL "https://raw.githubusercontent.com/bddicken/languages/$rev/levenshtein/$file" -o "$file" || break
  taskset -c 3 "$p/run.sh" "$file" || break
done
python3 "$p/lev_history.py"
```

[run.sh](run.sh) accepts at least two whitespace-separated byte strings.
Keep lengths and scores within `int` and pair lists and scratch within RAM.
Stable length sort precedes timing. Each unordered pair is computed once:
72 words give 2,556 pairs summing to 554,324, legacy 88 give 3,828 summing
to 1,454,164. [bench.cpp](bench.cpp) times planning, profiles, allocation,
shortcuts and full triangular output. It checks every pair outside the timer
against scalar DP, including startup cases for binary data, duplicates,
empty strings and block boundaries. After warmup, medians use five calls
per scalar row, 31 for C++ AVX2 and 33 rotating calls per Form AVX2 surface.

Native, matrix and search runs append to [history.jsonl](history.jsonl).
Set `LEV_HISTORY` to an absolute scratch file for disposable runs and
`LEV_NOTE` to label them. The log stores sorted input digests, not words.
`*` marks dirty sources. Savings compare previous and first matching CPU,
affinity, digest, protocol, implementation, sample count, variant and phase.
Negative means regression. Proof labels are not fresh checks.

```bash
lake build FormLang.Experiments.MyersFused
scripts/check-proof.py FormLang/Experiments/Myers{Simd,Fused}.lean
lake env lean --run "$p/CheckSimd.lean"
"$p/stagger/check.sh"
"$p/left_boundary/check.sh"
"$p/frontier/witness.sh"
```

`same_code` checks Sys and `asm!` scalar row instructions. In the experimental
[four-UInt64 ISA](../../FormLang/Experiments/MyersSimd.lean), `same_vector_code`
checks Sys against `asm! simd` for paired, first and last flags. `x86!` emits
Intel syntax independently. The runner compares all three assembled AVX2
`.text` sections before linking distinct functions. Timing differences do
not establish surface overhead. Interpreter checks exclude narrow lanes and
larger stream expansions. Guard pages test staggered reads, Clang ASan/UBSan
instrument C++ only, and the witness deliberately shortens a scratch build's
right edge. No end-to-end proof of the driver or machine code follows.

## Compare matched controls

Pass one option, e.g. `taskset -c 3 "$p/run.sh" input.txt --slide`.
Illustrative Core Ultra X9 388H observations below are medians of 51-call
group medians in ms. IDs are prefixes in the history, in fixture order.
Read **within each cell**: revisions, load and clocks differ. These effects
cannot be added. The first five controls use three ABBA blocks (three
forward/reverse triples for `--hybrid`), the rest four ABBA blocks.

| Option and change at measurement | 72 words | 88 words | CPU, sessions |
|---|---:|---:|---|
| `--batches` fixed four to planned hybrid | 0.3425 → 0.1977 | | 3, `14e9ec22` |
| `--lanes` 64-bit to adaptive | 0.5623 → 0.4930 | 2.0992 → 1.9474 | 1, `f9157e80` `ad051b43` |
| `--streams` two to three | 0.6159 → 0.5361 | 2.5444 → 2.1932 | 1, `56bdb782` `a73bd94a` |
| `--hybrid` Myers to repeated-byte counting | 0.4747 → 0.4103 | 2.1187 → 1.9774 | 1, `0f2f617d` `cf60df52` |
| `--quads` three to four hybrid streams | 0.4631 → 0.4377 | 1.9071 → 1.7627 | 1, `188459ed` `788061fe` |
| `--fusion` single-text register handoff | 0.2836 → 0.2742 | 1.4695 → 1.5031 | 1, `3c50386a` `e81302bd` |
| `--windows` triangular to overlapping | 0.3376 → 0.2964 | | 3, `63ea9ddb` |
| `--profiles` scatter to movemask | 0.3258 → 0.3177 | | 3, `4d4ded05` |
| `--corridor` full to fixed half-width (historical) | 0.2833 → 0.2616 | 1.6777 → 1.4491 | 3, `bd610c60` `ca593722` |
| `--alphabet` wildcard scan | 0.4649 → 0.4557 | 1.7865 → 1.8010 | 3, `8b6e887b` `50be3c75` |
| `--frontier` fixed to score-driven right edge | 0.3148 → 0.3050 | 1.4018 → 1.2939 | 3, `79f69ee3` `c3e070fc` |
| `--stagger` equal to mixed streams | 0.2411 → 0.2331 | 1.9137 → 1.9509 | 3, `1bddc5d7` `6c7fdc61` |
| `--slide` right only to both edges | 0.3222 → 0.3167 | 1.0536 → 1.0192 | 3, `92b207b0` `92df63bf` |

`--corridor` now toggles clipping including adaptive and skewed paths.
`--batches` and `--quads` can also change which specializations are eligible.
Use `--gap` for [work accounting](gap/README.md), not estimated speedups.
The pre-log run at `15c468f6` (CPU 3, fixed order, 5 scalar/31 SIMD calls)
measured C++ scalar 102.96/512.37 ms, Sys 171.99/874.88, `asm!` 167.39/795.02,
C++ AVX2 1.67/7.01 and two-stream `x86!` 1.19/4.77 on 72/88 words.

## Follow the shared driver

1. For `a` repeated `m` times against `s`, return
   `max(m,len(s)) - min(m,count(a,s))` by [MyersUnary](../../FormLang/Levenshtein/Unary.lean).
   Histograms resolve 1,521/1,937 pairs on the two inputs. `--hybrid` also
   tests a pure subsequence shortcut (all lanes must succeed), with no
   reliable extra gain. The C++ intrinsics control uses neither shortcut.
2. Minimize full-grid vector byte-steps over contiguous pattern batches.
   Groups of 9–16 require ≤16-byte patterns, 5–8 require ≤32 bytes, smaller
   groups use 64-bit blocks. Final scores widen to `int`. Interleave up to
   four equal-length texts. Single-block unequal quads can stagger when
   longest ≤ twice shortest and the next equal run stays intact. Each stream
   stops at its own end. [MyersFused](../../FormLang/Experiments/MyersFused.lean)
   checks phase arithmetic and fold resumption. Fuse 2–5 blocks of **one**
   text in registers, not concurrent streams.
3. For 16-bit lanes and ≥4 equal-length suffix texts of length `n` at least
   24 times the longest pattern, [certify](weighted/certificate.hpp) the
   whole suffix or fall back to Myers. If `c` pattern positions lie in the
   group's min/max byte interval, distance is ≥`n-c`. Greedily matching the
   pattern as a subsequence with out-of-range bytes as paid wildcards attains
   it on success ([MyersAlphabet](../../FormLang/Experiments/MyersAlphabet.lean)).
4. At a batch boundary, equal-length suffixes ≥512 bytes per word can change
   schedule. For [nine words](packing/packing.hpp), each text meets its four
   cyclic predecessors. Three triples use overlapping windows at offsets
   0/8/16 into six lanes, nine logical sweeps instead of twelve. Compare and
   movemask profiles apply to byte ranges spanning ≤33 values, otherwise
   scatter. For [25 or 33](symmetry/cyclic.hpp), rotate by `s=(n-1)/8`,
   patterns `0,s,2s,3s` against texts `3s+1..4s`, retaining three lanes.
   [MyersCover](../../FormLang/Experiments/MyersCover.lean) checks 9/75/132
   sweeps, optimal only for explicit four-pair coverage. The
   [forced ring](symmetry/measurements.txt) lost stream parallelism on nine words.

## Prune without guessing answers

[Clipping](band/interval.hpp) omits only diagonal edges. For equal length `n`,
leaving radius `r` and returning costs ≥`2r+2`. Use a trial `r=floor(0.46n)`
on long suffixes. Accept only if **every** restricted score ≤`T=2r+1`.
Otherwise replay that rotation at `floor(n/2)` and keep the safe radius for
all remaining rotations. Newly exposed right carries are two zeros (+1),
left boundaries start with +1 deletions. Reset both edges on rotation or retry.

* At row `p`, the minimum restricted excess `e = D(p,n)+p-n` across lanes
  bounds future right exits. Keep through `min(n,max(previous_hi,p+64+R))`,
  `R=floor(max(T-e,0)/2)`. Initialize from the actual previous edge.
* On triples, [slide](left_boundary/slide.hpp) by accumulating a lower bound
  on `D(p,j)+j-p` over **already discarded** columns. Raw high bits
  `A=!PH, B=MH` contribute `2-A-B`. Use the minimum across lanes as `e`
  in the same formula to stop at `p-R`. Up to four scans per block, never
  extrapolating. Equality to the budget is not enough to omit an edge.
* For complete nonfused mixed batches of ≥3 blocks with text length `n` ≥
  twice the longest pattern, use left `floor(longest/2)` and right
  `n-ceil(shortest/2)` without replay. A checked 35% trial cost 22% more
  cycles on disjoint alphabets despite winning both tuning inputs.

[MyersBarrier](../../FormLang/Experiments/MyersBarrier.lean) proves the exact
unrounded, fixed, no-retry radius threshold `floor((n-1)/2)` for positive
lengths. Skipping validation at radius 345 on the 750-byte witness gives
750 instead of 749. [MyersFrontierLimit](../../FormLang/Experiments/MyersFrontierLimit.lean)
exhibits a **false accept** from shaving even one marker column. An extra
LCS scan can certify score `U` if `U+LCS ≤ n+r+1`, but [lost about 37%](match_budget/results.csv).

## Search the recurrence

OpenCL GPU and driver required for screening. `uv` provides NumPy and
PyOpenCL. Edit distances still run on CPU. From the root with `p` and
`files` as above:

```bash
taskset -c 1 uv run --script "$p/search.py" "${files[0]}"
uv run --script "$p/xh.py"
uv run --script "$p/discovery/discover.py" --benchmark
taskset -c 1 uv run --script "$p/discovery/retest.py" "${files[@]}"
taskset -c 3 uv run --script "$p/joint/retest.py" "${files[@]}"
python3 "$p/joint/depth.py"
python3 "$p/cascade/search.py"
```

* `search.py` reconstructs the **old symmetric** joint control. Of 62,500
  chains, eight compute `c OR NOT(a OR b)`. It tests all 64 pairs and
  retests original `(0,0)`, control `(4,4)` and sweep winner. `MyersOpt`
  proves three gates minimal for this isolated expression with AND, OR, XOR,
  ANDNOT, free constants and reuse. `MyersXh` needs four for
  `(((e & p) + p) ^ p) | e` with wrapping ADD/SUB also allowed but no
  constants. Only the original survived 18,788,136 GPU encodings.
* The symmetric joint control reuses `U=E & P` and `S=P+U` instead of materializing
  Xh. `MyersJoint` proves the identity, `MyersGates` the six Boolean gates
  after that fixed prefix with sum treated as independent. The depth script
  finds depth four, not four cycles.
* Discovery derives transfers from local DP, screening 576 ordered two-bit
  encoding pairs. `--benchmark` cross-checks against CPU breadth-first search.
  [MyersEncoding](../../FormLang/Experiments/MyersEncoding.lean) checks packed
  identities and gate bounds with merged match supplied. Vertical `(1,0,2)`
  and horizontal `(3,1,0)` cost 3+3 isolated gates versus ≥4+4 for a common
  code. CPU 1 paired runs `3c2191e8`/`55cebd4b` saved 9.6%/8.5% against
  symmetric controls. Nonfused final blocks recover carry by `S XOR P XOR U`
  (`MyersCascade`), saving an operation. Earlier blocks need the outgoing bit.
* Arc B390 only: `uv run --script "$p/xe_masks.py"` uses `ocloc` for the
  shell and Form Xe3 for the SIMD16 body. A shell or metadata hash mismatch
  requires ABI review (tested with runtime 26.40.40196.8-1 and IGC
  1:2.42.6-1). `--tune` screens 96 variants. All 62,500 bytes are
  checked per launch. At `4cefbab`, five 100-sample kernel-event medians
  gave 4.375 µs tuned vs 4.895 OpenCL C and 5.208 packed Form. Setup and
  readback excluded. No GPU semantics proof or end-to-end speedup follows.

## Recheck alternatives

Build the relevant [experiment modules](../../FormLang/Experiments/) explicitly.
For example, after `--gap` has built the corridor imports:

```bash
lake build FormLang.Experiments.Myers{Barrier,TwoColumn,Reads}
scripts/check-proof.py FormLang/Experiments/Myers{FrontierLimit,LeftEdge,MatchBudget,Scan,Encoding,Opt,Xh,Joint,Gates,Cascade,Cover}.lean
python3 "$p/symmetry/cover.py"
python3 "$p/reuse.py" "${files[@]}"
taskset -c 5 "$p/strips/run.sh" "${files[@]}"
d=$(mktemp -d)
g++ -std=c++17 -O3 "$p/representation/tiles.cpp" -o "$d/tiles"
"$d/tiles" "${files[@]}"
lake env lean --run "$p/Emit.lean" "$d"
taskset -c 2 "$p/symmetry/run.sh" "$d" "${files[@]}"
taskset -c 3 "$p/carry/run.sh" "${files[@]}"
```

* `MyersReads` needs 2n worst-case adaptive byte queries for two n-byte
  strings. `MyersState` requires 8n fixed state bits if the first string
  cannot be revisited. Neither bounds CPU time. Trie reuse saved only
  0.22%/0.07% of transitions. Over 80% of 8×8 tile lookups missed a 4 MiB
  memo table. These are work counts, not hardware cache measurements.
* Width-five scalar strips were about 41× slower on 750-byte subsets at
  `326f2c7`. `MyersScan` rules out independent pointwise carry updates
  `g OR (p AND carry)` with a common decoder: repeated symbols stabilize
  after one step but `aaa` against `xy` requires 0,0,1. Dependent scans,
  permutations and final-score-only algorithms remain open.

For historical probes use full Git history, tar and one idle, pinned core
with user perf access. [Raw events](tuning/events.hpp) require an Intel 06_CC
P-core and uninterrupted counting. PMU passes can include validation and
output destruction, unlike wall timers. Do not bypass layout or CPU guards.

```bash
taskset -c 1 uv run --script "$p/tuning/tune.py" "${files[@]}"
taskset -c 3 uv run --script "$p/tuning/registers.py" "$d" "${files[@]}"
taskset -c 3 "$p/stagger/check.sh" --cycles "${files[@]}"
taskset -c 3 "$p/weighted/run.sh" "${files[@]}"
taskset -c 3 python3 "$p/cascade/race.py" --retest "${files[@]}"
for probe in adaptive/probe skew/race budget/probe frontier/probe left_boundary/probe; do
  taskset -c 3 python3 "$p/$probe.py" "${files[@]}"
done
taskset -c 3 python3 "$p/match_budget/probe.py" "${files[0]}" "${files[0]}"
```

* [Right-edge](frontier/screen.csv) and [left-edge](left_boundary/screen.csv)
  screens support per-block refresh and four full scans. [Stagger cycles](stagger/cycles.txt)
  fell on both inputs despite mixed wall results. The weighted planner tied,
  reversing groups lost cycles despite fewer steps, and substitution-budget
  probes lost to the alphabet certificate. For the earlier left-edge
  sampling control pass `--left` to `frontier/probe.py`.
* The tuner also needs OpenCL. Neither register permutations nor tail
  regrouping consistently won. Keep greedy grouping without clearing scratch
  already overwritten by first blocks. [Fusion trials](fusion/results.txt)
  favored single streams only. [Packed carries](carry/generate.py) at 32 or
  16 bytes lost to 64. Only high bits cross blocks, now extracted on load.
  [Byte lanes](layout/run.py) helped synthetic short words but never ran on
  these fixtures.
* Historical assembly rewriters require matching emitters. Use `Emit.lean`
  from `04a5b08` in a fresh `$d` for `"$p/packing/run.sh" "$d" "${files[@]}"`. For
  `"$p/fusion/run.sh"` put `a46a1e3` emissions in
  `$JCODE_SCRATCH_DIR/levopt/profile` and fixtures in `levopt/{words,legacy}`.
  `python3 "$p/layout/run.py" "$d" "${files[@]}"` needs `a46a1e3` native
  assembly. Old compressed strides are incompatible with clipping.
