# Levenshtein resource gaps

[72-word report](REPORT.md) · [88-word control](HOLDOUT.md) · [Lean model](../../../FormLang/Experiments/MyersGap.lean)

Run from the checkout root with the [benchmark inputs](../README.md). This
uses the same AVX2/Linux dependencies as the normal benchmark plus GNU
`objdump` and Python 3. Choose an available core.

```sh
taskset -c 3 experiments/levenshtein/run.sh levenshtein-words.txt --gap > report.md
scripts/check-proof.py FormLang/Experiments/MyersGap.lean
python3 -m unittest discover -s experiments/levenshtein/gap
```

`matrix/all.sh` also appends this diagnostic to its Markdown stdout. Replaying
old timing logs alone cannot reconstruct the diagnostic: it requires the
corresponding assembled code and a dispatch trace. Ordinary timing runs and
search trials do not collect it. `LEV_HISTORY` can point at a separate log.

## Active algorithm and control

The diagnostic runs the same compiled sweeps three times: full, with
[diagonal pruning](../band/README.md), and with the additional
[alphabet certificate](../weighted/README.md). The last path may eliminate
complete suffix groups from 16-bit Myers batches. The replacement SIMD scan
is timed but not included in the assembly-only instruction totals. The full-grid certificate is applied
only to the unclipped control. For the active algorithm the report counts
kernel iterations and actual carry reads and writes independently. New columns
can be initialized by the driver; abandoned columns need not be read. These
counts are not the logical handoff lower bound. No CPU or unrestricted gap
is inferred from either trace.

## What is certified

`MyersGap.capacity w` is an actual Form interface. One charged step increases
useful progress by at most `w`. The progress invariant holds for all Form
programs at that interface, including arbitrary state-dependent branches and
repetitions. `lowerBound` proves the ceiling of demand divided by capacity;
`tight` applies `optimal_of_gap_zero` to a program attaining it **in this
relaxation**. `certify` returns a dependent record containing `LowerBound`,
`WithinGap`, `Optimal` for the relaxed witness, and the exact gap equation.
It rejects counts below the floor. `fullSweepGap` uses `gap_vs_any` to bound
the possible reduction for any competitor meeting the workload contract.

The model excludes pairs resolved by the driver's repeated-byte shortcut.
Each remaining unordered pair needs one independent complete sweep, with a
choice of which string is the pattern. For pattern length `a` and text
length `b`, charge:

* `B = padded(a) * b` bit-updates. The minimum permitted lane width is 16
  for up to 16 pattern bytes, then 32 for up to 32, otherwise 64 per block
  including the partial last block. Capacity: 256 bits per vector step.
* `H = (ceil(a/64) - 1) * b` horizontal handoffs between blocks. Capacity:
  four independent pattern lanes per vector handoff. A handoff carries both
  signs together. Register fusion avoids memory transfers, not logical edges.
* `B + 64*H` with capacity 256 for the illustrative equal-weight sum of the
  two operation counts. This is not a processor timing model.

* `3252*B + 1782*64*H` with capacity 256 for a weighted score in milli-points.
  These coefficients come from a four-stream calibration. This is still a
  full-sweep model, not a lower bound on cycles for hardware or the active code.

For each resource separately, sum the cheaper orientation of every pair
and round up **once**. This optimistically allows perfect pooling of unused
lanes across different texts, blocks and lengths. The fixed-direction floor
only applies to shorter-pattern schedules. The direction that saves the most
steps need not minimize carries, so the two potential savings cannot be added.
The bound does not apply to a different recurrence, skipped cells, shared
work across pairs, or extra shortcut algorithms. Zero gap certifies only the
modeled resource. A positive gap can be entirely due to unattainable packing.

## Evidence boundary

The timed executable is unchanged. A second binary wraps the actual kernel
table, records calls and text lengths, and executes and checks all three
surfaces against scalar DP. Counts must agree, and `run.sh` compares their
assembled `.text` bytes. Fused calls charge their actual block depth. The
trace expands the disassembled loops using their entry and exit paths and the
per-byte iteration count. The checker rejects unexpected branches or a
mismatch between modeled calls and profile loads or carry moves. Register
handoffs are not counted as memory traffic. These checks assume the current
kernel layout and ABI. They do not verify machine semantics in Lean.

The numerical demand uses Lean definitions, with an independent Python
cross-check including integer rounding. The nine-word oracle theorem and
isolated Boolean bounds are distinct local results. Neither is multiplied by
an assumed latency. Timings come from the uninstrumented run only, matched by
session, sorted input digest, CPU, revision and validation. No hardware cost
completeness or end-to-end execution-time lower bound has been established.
