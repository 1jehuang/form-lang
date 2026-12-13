# Can one carry layer consume two text bytes?

**Not in the independent pointwise carry model below.** Keep the existing
Form kernels. This experiment is distinct from `discovery/` (recode a single
cell), `representation/` (memoize square tiles), and `encoding/` (change the
handoff between 64-bit blocks). We synthesize a one-row transition spanning
multiple adjacent columns directly from unit-cost Levenshtein, with no
Myers formulas or training inputs. No claim of novelty in the literature.

## Search

For width w, input is the left vertical difference and w equality bits.
The state is w horizontal differences in {-1,0,1}. Set the northwest cost
to zero. Evaluate the cells left-to-right once at generation time. Emit one
lookup returning the next horizontal state and right vertical difference.
At runtime no intermediate column is stored. Start with all +1 at the top;
recover the final distance from text length plus the final vertical sum.

`synthesize.py` partitions states by observable right-edge outputs, then
refines by successor classes until stable. Counts by suffix length:

| width | distinguishable states |
|---:|---|
|1|3|
|2|5, 9|
|3|7, 22, 27|
|4|9, 40, 75, 81|
|5|11, 63, 171, 236, 243|

These counts assume arbitrary input symbols and initial deltas, not necessarily
reachable string pairs. For width two even restricting to either equal or
distinct text bytes still separates all nine. Exhaustively testing the 255
nontrivial binary partitions up to complement found just one admitting a
kill/propagate/generate transition for every symbol: first delta negative.
That's the familiar first carry, not an independent carry for the second.

## Stronger obstruction

`MyersTwoColumn.lean` proves local conservation and a separation result
when both outgoing edges are visible. `MyersScan.lean` proves a different
claim about **only** the last vertical edge. On a fixed symbol each carry
updates by `g OR (p AND carry)`, so any number of independent carries
stabilize after one repetition. This includes independent additions with
pointwise operands. On `aaa` against `xy` the strip must instead emit
0,0,1. A position-independent decoder cannot distinguish steps two and three.

Local shifts can distinguish the start, so also consider a block of n
ordinary (+1) mismatches, a zero-delta mismatch, and n more ordinary
mismatches, n >= 1. Starting from (-1,-1), one block leaves (0,-1), two
leave (0,0). A final second-byte match distinguishes them. Lean proves this
for all n, closure of carry updates under composition, and the contradiction
**given** identical block updates and a common suffix decoder. For bounded,
translation-invariant local context before/after a scan, put more filler than
the context radius around the repeated blocks so the neighborhoods coincide.
That reduction is reasoning about the model, not a verified compiler pass.
`witness.py` searches for the marker/probe and checks real strings by scalar
DP: after `aa`, append `xy` against `bbxy B (B a B)^k B y` without spaces,
where B is n copies of b and k is 1 or 2. The last delta is 1 or 0 respectively.

Not excluded: nested scans, cross-bit permutations, nonuniform position
masks, a different traversal, or an algorithm needing only a final score.
This is not a general two-add lower bound for AVX2. The next bit-parallel
search should allow a second scan to consume the first scan's results.

## Matched experiment

From the repo root using the parent README's pinned inputs:

```sh
lake build FormLang.Experiments.MyersTwoColumn
scripts/check-proof.py FormLang/Experiments/Myers{TwoColumn,Scan}.lean
taskset -c 5 experiments/levenshtein/strips/run.sh levenshtein-words.txt input.txt
```

CPU 5, incumbent at `326f2c7`, only 750-byte words, median ms of five
calls after one warmup, reversing order each round. Generated tables are
compiled in. Input selection and scalar validation are outside the timer.

| pairs | Form native | w=1 | w=2 | w=3 | w=4 | w=5 |
|---:|---:|---:|---:|---:|---:|---:|
|36|0.2619|52.07|26.14|17.41|13.22|10.79|
|300|2.1502|437.58|219.55|145.14|116.20|89.30|

The scalar table approach improves with width but is still about 41x slower
than the SIMD incumbent on both subsets. Not full leaderboard numbers. Every
output checked against scalar DP (sums 23982 and 199757), plus binary strings
through length six, empty, duplicate, random and boundary inputs. These tests
do not prove the generator or native code correct.
