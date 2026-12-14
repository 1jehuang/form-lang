# Exact matrix bounds | 72 words, 2,556 unordered pairs

Fix lengths, not contents. Return every unit-cost byte edit distance exactly.
Allow sharing across pairs and any algorithm. The video run `14e9ec22f10c`
used these lengths. The measurements in [REPORT.md](REPORT.md) describe one
input, not the worst case. Neither chart assumes Myers.

## 0. Specification only (Lean checked)

Keep only the known lengths, arbitrary byte contents and the exact sum of
unordered distances. Any answer from which this sum can be recovered also
qualifies. No evaluation model, storage limits, instruction vocabulary,
branching restrictions, or requirement to materialize individual scores.

```text
Worst-case minimum number of fixed byte positions determining the answer
Lower   ████████████████████████████  9,687
Upper   ████████████████████████████  9,687
Unrestricted operations                no fixed unit
```

[MatrixReads.certificate72](../../../FormLang/Experiments/MatrixReads.lean)
quantifies over any answer function and decoder. On zero input every pair is
at its length-difference minimum. Changing any one byte to 1 increases at
least one distance and cannot decrease another, so even the sum changes.
Fixing every position trivially suffices. This counts original coordinates,
not bits of compressed information, reads, or time. The checksum-only
contract is a deliberate relaxation, not a claim about benchmark admission.

[MatrixEscape.escape72](../../../FormLang/Experiments/MatrixEscape.lean)
refutes carrying the scalar floor to arbitrary operations: if one primitive
can consume two whole words and return their distance, 2,556 primitives
suffice even for the full matrix. Fan-out, routing and zero are free here.
This changes several assumptions together, not a proof that any one is
individually essential. It hides work inside primitives, not a CPU speedup.

## 1. Adaptive input queries (Lean checked)

```text
Worst-case byte queries, computation and storage free
Lower   ████████████████████████████  9,687
Upper   ████████████████████████████  9,687   gap 0
```

Read each byte once, then compute from the stored values. Conversely, run any
correct deterministic adaptive query tree on all zeros. If it skips one byte
in a word of length a, change just that byte to 1. Another all-zero word of
length b ≥ a exists because nine words tie at the maximum. Their distance goes
from b−a to b−a+1 but the tree follows the same path. This contradicts exactness.
This counts byte queries, not loads, cache traffic, or the native kernel's reads.

[MatrixReads.tight72](../../../FormLang/Experiments/MatrixReads.lean) checks both
bounds. Recheck with `scripts/check-proof.py FormLang/Experiments/MatrixReads.lean`
after building its import. The mapping from file to lengths is checked separately below.

### Assumption audit: how many observations?

Count groups of original byte positions, not loads or cycles. Let `p` be the
initial footprint budget, `w` the maximum footprint per paid observation and
`k` the worst-case observation budget. Internal work is unpriced. Accounting
means that fixing the covered source coordinates on a run fixes its answer.
Preprocessing must be included: a summary of the whole input is not charged
just its encoded size. Overlaps, unequal widths and adaptive traces are allowed.

[MatrixTraffic.feasible](../../../FormLang/Experiments/MatrixTraffic.lean)
proves an exact answer admits such an accounting **iff** `p + k*w ≥ 9687`.
Necessity uses the zero request. Sufficiency takes the first `p` positions
and [groups the rest](../../../FormLang/Experiments/MatrixWidth.lean). This is
a coverage construction, not a CPU implementation.

| Initial budget | Width cap | Minimum worst-case groups | Effect on 303 floor |
|---:|---:|---:|---|
| 0 | 32 | 303 | baseline |
| 22 | 32 | 303 | starting empty is unnecessary |
| 23 | 32 | 302 | explicit counterexample |
| 0 | 33 | 294 | explicit counterexample |

The exact condition for the floor is `p + 302*w < 9687`, not a particular
pair of restrictions. Without accounting, even an empty log passes the size
tests (`unaccounted`). A hardware application must separately justify its
coverage and budgets. No CPU width or throughput is assumed here.

## 2. Computation (scalar circuit bounds)

Model: straight-line scalar circuits with 16-bit unsigned values, zero-extended
input bytes, free constants and wire reuse. Each inequality test (0/1), addition
or minimum takes two inputs and returns one value at unit cost. No tables,
branches or SIMD. Return one wire per distance. This is not an x86 model.

```text
Upper bounds (same gate model throughout)
Original   ████████████████████████████████████  265,431,090
Factored   ██████████████████████████████        221,192,575
Banded     ██████████████████████████            190,331,515
Lower: 9,686 → 12,171 → 12,242   Retained cells: 38,066,303
Upper reduction: 28.29%   Upper/lower: 15,547.42
```

### Constructive upper bound

The original 44,238,515 cells each used six gates. Share the axial increment:
`min(1 + min(up,left), diagonal + (x != y))`. This uses five gates. For lengths
`a ≤ b`, let `k = ceil(a/2)`. At positive remaining lengths `i,j`, compute a
cell only when `i-j ≤ floor(a/2)` and `j-i ≤ b-k`. Otherwise wire in the
constant `i+j`, an actual delete-then-insert path. Boundaries are constants too.
No runtime guards are needed. Each excluded corner has `k(k-1)/2` cells.

Why safe? A path of cost at most `b` exists. Moving outside either margin
would require more than `b` edits just to reach that displacement and then
finish. [MatrixBand.exact](../../../FormLang/Experiments/MatrixBand.lean)
proves exactness by following an optimal predecessor. Values never exceed
`i+j ≤ 1500`. [MatrixCell](../../../FormLang/Experiments/MatrixCell.lean)
checks the rewrite and UInt16 arithmetic. The circuit unrolling and total gate
counts are analytical, checked numerically by the script, not a Lean compiler proof.

### Lower bound for any circuit in this model (analytical)

A wire's support consists of the input bytes that can individually change its
value. Each pair output has exactly the bytes of its two words as support.
Indeed, hold one word all zeros and the other all ones. Changing any selected
one to zero reduces distance by one by `MyersUnary.unary`, in either length
order. Swap roles to cover both words. All lengths are positive, so the 2,556
supports are distinct and none is a free input or constant.

Start with one component per byte. Process gates in order, joining components
**only as needed to put the new wire's support in one component**. A gate's
support is contained in the union of its operands' supports. Thus each gate
makes at most one merge, even if it cancels some dependencies. All bytes end
connected by the pair outputs, requiring 9,686 merges.

Mark the first gate producing each requested output. At most 71 marked gates
can merge components: draw their merging pairs as edges on 72 word vertices.
A cycle is impossible because its last edge would already have both complete
words connected by the earlier path. Therefore at least 2,556 − 71 marked
gates are additional to the merges. This gives **12,171 gates** even with
unlimited reuse, including reuse of outputs as intermediates.

### Why no output gate can merge components

For lengths `3 ≤ n ≤ m`, build a graph on the two words' byte positions.
An edge means we can fix every other byte so that varying these two bytes
between 0 and 1 gives the distance table `[[m−1,m],[m,m−1]]`.

* Connect positions `i,j` (zero based) whenever `0 ≤ j−i ≤ m−n`.
  Fill the remaining shorter word with 2 and the longer with 3. The only
  possible match is the selected pair, alignable without deleting a shorter
  byte. These intervals overlap and cover the longer word when `m > n`.
* For `m = n` also connect `i,i+1` for every `i < n−1`. Add one fixed match
  using symbol 4 at `k,k+1` for a different `k < n−1`, possible since `n ≥ 3`.
  The diagonal has no matches. With a shift by one we collect both matches
  exactly when the selected bytes agree. An alignment deleting `d` shorter
  bytes and taking `h` matches costs `m+d−h`, so no other alignment beats this.
  These adjacent edges connect all the diagonal pairs.

Thus any split of a pair's support separates some checkerboard edge. If the
last gate joined two separate components, each operand could depend on at most
one of those two bytes. But inequality cannot return `m`, minimum cannot put
both high values off diagonal with both low values on diagonal, and addition
would require the two diagonal sums to agree modulo 65,536 (they differ by 2).
All 2,556 outputs are therefore additional to the 9,686 merges: **12,242**.

[MatrixCircuit](../../../FormLang/Experiments/MatrixCircuit.lean) checks the
conditional counting theorem `lower`, the three gate cases and the implication
from crossing witnesses to `Unsplit`. [MatrixSensitivity](../../../FormLang/Experiments/MatrixSensitivity.lean)
checks byte sensitivity and distinct pair functions. The graph construction,
its distance argument and the full numerical instantiation remain analytical.
The regression checks small instances, not the general proof.

The gap remains large. These numbers do not bound the timing of the AVX2 run.

### Reproduce

From the checkout root with the [pinned input](../README.md):

```sh
lake build FormLang.Experiments.MyersSkew
lake build FormLang.Experiments.MatrixReads FormLang.Experiments.MatrixWidth
scripts/check-proof.py FormLang/Experiments/Matrix{Reads,Escape,Cell,Band,Sensitivity,Circuit,Width,Traffic}.lean
python3 -m unittest discover -s experiments/levenshtein/gap -p test_matrix_bounds.py
python3 experiments/levenshtein/gap/matrix_bounds.py levenshtein-words.txt
```
