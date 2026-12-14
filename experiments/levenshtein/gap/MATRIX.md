# Exact matrix bounds | 72 words, 2,556 unordered pairs

Fix lengths, not contents. Return every unit-cost byte edit distance exactly.
Allow sharing across pairs and any algorithm. The video run `14e9ec22f10c`
used these lengths. The measurements in [REPORT.md](REPORT.md) describe one
input, not the worst case. Neither chart assumes Myers.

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
Lower: 9,686 → 12,171   Retained cells: 38,066,303
Upper reduction: 28.29%   Upper/lower: 15,638.12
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

The gap remains large. These numbers do not bound the timing of the AVX2 run.

### Reproduce

From the checkout root with the [pinned input](../README.md):

```sh
lake build FormLang.Experiments.MyersSkew
scripts/check-proof.py FormLang/Experiments/Matrix{Cell,Band}.lean
python3 experiments/levenshtein/gap/matrix_bounds.py levenshtein-words.txt
```
