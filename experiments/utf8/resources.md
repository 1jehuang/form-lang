# Dense UTF-8 loop: which costs are necessary?

`lake build FormLang.Experiments.Utf8Resources` checks the claims below in
`FormLang.Utf8.Resources`. Objective: minimize resource counts and dataflow
span for interior 32-byte blocks, not elapsed time.

**General read floor (`reads`).** On every valid n-byte input a deterministic
exact validator with length free and otherwise unrestricted computation must
observe all n bytes (`Reads.covers`). Flatten each adaptive load into at most
32 byte queries, with no input-dependent advice or other input channel. Then
`n ≤ 32 * loads`, hence at least one load per 32 bytes on average. This is a
whole-input bound, not a charge per iteration if bytes can be reused. It does
not require four loads. The current step reads 128 operand bytes over a
35-byte union, not necessarily 128 bytes of cache or DRAM traffic.

**Restricted optimum (`floors`, `attained`).** Fix a branchless vector
pipeline with constants resident and no cross-block reuse except one error
accumulator. `Block` allows arbitrary binary classifier trees, leaf order,
repeated sources and duplicate loads. It relaxes correctness to a necessary
condition: the observed nibble sources alone suffice to decide `flagged`.
Each leaf uses the direct current or previous 32-byte window, a shared shift
for each distinct high source, then its own mask and shuffle. Each fork costs
one instruction, no shared subtrees. The other two direct windows feed a
saturating subtract and a rounded average, OR and sign mask. XOR merges classifier and carry,
then OR updates the accumulator. These fixed stages are assumptions, not
independent optima added together.

`lookup_minimum` forces all three sources: omitting one would make the other
two sufficient. Thus four distinct windows, two shifts, three masks, three
shuffles and at least two forks are necessary. With carry and merge the sum
is **20 instructions including loads**. With unit depth per operation, a
high leaf takes four levels, a low leaf three. A tree ready by level five
cannot contain both high sources and a third leaf. Hence classifier depth
at least six and step depth **eight**. The manual shape of `Utf8.step` in
`Utf8.lean` meets all floors. This is not a machine-code correspondence proof.
`accumulated` gives a tight **N + 7** levels for N positive blocks with all
addresses ready and only the final OR serialized. It is not eight per block.

**GFNI variant (`affineFloors`, `affineAttained`).** In the alternate tree
model each high extraction is one affine instruction instead of shift and mask.
All three leaves now require three levels. Two forks plus XOR and OR give
seven levels. The direct step meets the floor of 18 instructions, four loads
and three table shuffles. This is zero gap in this model only. The general
read floor still leaves a gap of three loads per step on average.

**Conditional throughput (`throughput`).** Repeat one shape u times per
`blocks:` iteration with exactly vptest, jnz, add, sub, cmp, jae for control. For I complete
iterations in T ticks, assume aggregate capacity at most T times L loads,
S shuffles and W instructions respectively. For positive capacities and u,

    T ≥ max(4 I u / L, 3 I u / S, I (20 u + 6) / W).

At u = 4 this is 16 loads, 12 shuffles and 86 instructions per 128 bytes.
`affineThroughput` substitutes 18 for 20, giving 78 instructions.
These are architectural operation counts, not micro-ops. No capacity or
latency assumption is asserted for any CPU. The bound excludes setup,
sparse/ASCII paths and tails. Alternative window reconstruction, fused
stages, DAG sharing and different classifiers remain open competitors.
