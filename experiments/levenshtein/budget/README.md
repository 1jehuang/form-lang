# Rejected short-pattern substitution budgets

This is an isolated experiment, not a default shortcut. Run from the root:

```sh
taskset -c 2 python3 experiments/levenshtein/budget/probe.py levenshtein-words.txt input.txt
```

The script extracts the `de7d647` driver in scratch and links the current
emitter's original sweeps. It needs the same Linux perf access as the weighted
probe. It tests eight 32-bit lanes of patterns up to 31 bytes long against a
long equal-length suffix. One-hot cursors track the longest prefix matched
with at most zero, one, or two substitutions, allowing arbitrary insertions.
For each text byte, advance on a match or spend one unit to advance from the
previous budget. Read the minimum successful budget. For length difference
g ≥ 0, an alignment with any deletion costs at least g+2, so a successful
budget ≤ 2 needs no deletion search. If any lane fails, the normal driver
recomputes all affected pairs. All measured answers were checked against
scalar DP; this is not an end-to-end proof.

With the CPU 2 control at 797,760 cycles, one-substitution probes with a
second pass on unresolved groups took 811,036 / 807,816 / 805,858 cycles for
four / three / two streams. A direct two-substitution single stream took
801,740. None improved on the control, so the active 16-bit alphabet
certificate remains unchanged.
