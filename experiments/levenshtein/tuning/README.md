# Counter-guided AVX2 search

From the checkout root with the two inputs described in the parent README:

```sh
taskset -c 1 uv run --script experiments/levenshtein/tuning/tune.py levenshtein-words.txt input.txt
taskset -c 1 experiments/levenshtein/run.sh levenshtein-words.txt --fusion
scripts/check-proof.py FormLang/Experiments/MyersFused.lean
```

The tuner needs a single Intel 06_CC performance core, an OpenCL GPU,
Python with uv, and permission to read user-space perf events. The raw
event selectors in `events.hpp` are model-specific. It refuses missing or
multiplexed counters rather than silently extrapolating. It does not require
the perf CLI or change kernel settings. `--fusion` needs no GPU or counters.

1. Compare the live fused kernel with an otherwise identical driver with
   the four fused function pointers cleared. Collect six separate passes
   of four events, each averaged over 17 validated calls. PMU passes include
   output comparison and destruction, unlike the independent 51-call timer.
2. Screen 144³ instruction encodings on GPU, including invalid operands that
   the kernel discards. Inputs are the two shifted horizontal bits and XV.
   Require both outputs over all six valid rows. Canonicalize commutative
   gates and replay each survivor on the host. This leaves two sequences.
3. Rank candidates by geometric mean of relative cycles on both fixtures.
   Backend pressure above memory plus frontend pressure expands the schedule
   search. Low memory/frontend pressure reduces address-folding and alignment
   trials. Always try two-byte unrolling, with a one-byte peel for odd lengths.
4. Retest the best challenger against the original in four fresh ABBA blocks.
   Results are observations. No change to the emitter is made by this script.
   Scalar DP is checked outside each timed call, not just via a checksum.

## CPU 1 results

Session `9bea0d93ab964c4ea9093ec40d0344bd` (72 words) and its companion
88-word session in `../history.jsonl`. Six group medians per side:

| Words | Unfused cycles | Fused cycles | Unfused instructions | Fused instructions |
|---:|---:|---:|---:|---:|
|72|1,166,450|1,123,870|5,464,030|5,381,570|
|88|4,826,830|4,782,940|24,600,500|24,518,000|

On 72 words, the fused version also reduced load micro-ops from about 818k
to 789k and store-data micro-ops from 353k to 337k. The direct `--fusion`
run measured 0.28359 vs 0.27424 ms on CPU 1. The 88-word cycle reduction was
small and wall time was inconsistent: the direct CPU 1 run regressed 2.3%,
while the [CPU 2 experiment](../fusion/README.md) improved by 0.85%.

The fused control's median backend, memory and frontend event ratios across
fixtures were 37.7%, 1.1%, and 0.7% of slots. These are search heuristics,
not disjoint percentages of elapsed time. The best scheduling challenger,
`g1-0123546-10`, replaced the last ANDNOT with an OR, swapped two operations
and folded carry offsets. Holdout cycles changed by +0.10% and -0.34%; the
wall-time results did not justify replacing the existing schedule.

The fused lowering is shared by all three Form paths. It keeps only 2–5
blocks of a **single** text in registers. Multiple simultaneous texts use
the original implementation. Historical mask and encoding-control trials
omit fusion on both sides. Lean checks the carry handoff and an alternate
Boolean expression, not the complete native implementation or cycle costs.

The CPU 3 full leaderboard session `aa11ff67e3e7474bbe34b20aae724a3c`
recorded a best Form median of 0.3307 ms. Its separate 72-word control
`d8ea28086a074506846afff8e7b4db0b` measured 0.35640 ms without fusion and
0.34226 ms with fusion (3.97% less time, median of eight 51-call medians).
Use that comparison, not the change in leaderboard records, for attribution.

## Register allocation and tail scheduling follow-up

On a single Panther Lake P-core with perf access, pass a fresh scratch
subdirectory and both fixture paths. Run from `experiments/levenshtein`:

```sh
d=$(mktemp -d "$JCODE_SCRATCH_DIR/regtest.XXXXXXXX")
taskset -c 3 uv run --script tuning/registers.py "$d" "$words" "$legacy"
taskset -c 3 python3 tuning/tails.py "$d" "$words" "$legacy" "$words"
```

`registers.py` tested 36 combinations of physical vector register renaming
and local topological ordering. Only unmasked, full-register AVX2 operations
without memory operands are reordered. Loads, stores, scalar ops and control
flow are barriers. The normal schedule and fused single-stream functions
remain available throughout. The search predates overlapping windows and
continues to exclude them from both sides. Two screening passes select the
challenger by sum of relative cycles, then five ABBA blocks retest it.

| Input | Original cycles | r9s0 cycles | Original ms | r9s0 ms |
|---|---:|---:|---:|---:|
| 72 | 1,127,950 | 1,126,585 | 0.36437 | 0.36350 |
| 88 | 4,786,015 | 4,809,555 | 1.55099 | 1.55728 |

No consistent gain. No register permutation was adopted. See also the
[carry packing](../carry/README.md) and [deferred extraction](../encoding/README.md)
experiments. The former lost despite reducing bytes. Deferring shifts had
little effect on 72 words, so the shared carry ABI is unchanged.

`tails.py` pins the pre-window driver and tests 8 policies in seeded shuffled
order, eight 31-call groups each. Policy 0 is greedy. 1 avoids a final single
by using triples for nine/six remaining equal texts, 2 splits five into
3+2, and 3 splits six into 3+3. Adding 4 omits clearing the carry array.
On CPU 3, medians of 72/88/72 groups in milliseconds:

| Policy | 72 | 88 | 72 repeat |
|---|---:|---:|---:|
| 0 | 0.29572 | 1.28137 | 0.30044 |
| 1 | 0.29675 | 1.28369 | 0.30532 |
| 2 | 0.29900 | 1.28609 | 0.30741 |
| 3 | 0.29647 | 1.28129 | 0.30490 |
| 4 | 0.29350 | 1.28088 | 0.29819 |
| 5 | 0.29413 | 1.29732 | 0.30250 |
| 6 | 0.29600 | 1.28230 | 0.30437 |
| 7 | 0.29345 | 1.27908 | 0.29783 |

Keep greedy grouping outside the specialized covers. Policy 4 avoids an
unnecessary clear: each first block overwrites all live carries before any
later block consumes them. Single-block and fused paths never read scratch.
The tiny differences between 4 and 7 do not justify the additional branch.
