# Levenshtein resource gaps

[Problem-level bounds and charts](MATRIX.md) · exact input queries and scalar circuit interval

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

The diagnostic runs the same compiled sweeps six times: full, with
[diagonal pruning](../band/README.md), with the additional
[alphabet certificate](../weighted/README.md), with the [right frontier](../frontier/README.md),
with staggered streams, then with the [sliding left cut](../left_boundary/README.md).
Staggering conserves vector work by lane width. The final step also scans raw
carry slots in C++; that traffic is reported separately from assembly traffic.
Both frontier controls require equal kernel call counts. The alphabet check may eliminate
complete suffix groups from 16-bit Myers batches. The replacement SIMD scan
is timed but not included in the assembly-only instruction totals. The full-grid certificate is applied
only to the unclipped control. For the active algorithm the report counts
kernel iterations and actual carry reads and writes independently. New columns
can be initialized by the driver; abandoned columns need not be read. These
counts are not the logical handoff lower bound. No CPU or unrestricted gap
is inferred from either trace.

## Conditional cycle floors

`--gap` also applies [TraceCapacity](../../../FormLang/Hardware/TraceCapacity.lean)
to the **active** kernel instruction stream, not the full-sweep control.
For each resource, a candidate execution must cover the demand with a list
of per-cycle credits, each at most the proposed cap. `exact_bound` proves
the least common cycle budget is the maximum of the rounded-up ratios.
`strengthen` allows adding more cuts without weakening the result. The
converse fills each resource independently. It does not construct a legal
x86 schedule. Branches, dependencies, port conflicts and stalls beyond the
listed caps are free.

The default widths are **scenario inputs**, not Intel specifications.
To explore alternatives, pass any number of demand:positive-width pairs:

```sh
lake build FormLang.Hardware.TraceCapacity
lake env lean --run experiments/levenshtein/gap/Capacity.lean 3328040:8 14632288:128
```

Output is one cycle floor per cut, then their maximum. To use `world_floor`
for real hardware, justify the dynamic counts and the caps in those exact
units over the same window. In particular, architectural instructions
are not retirement slots or micro-ops (fusion matters), and logical operands
need not cross a memory interface. Work already issued before the window or
buffered past its end must be accounted for. No clock rate, silicon refinement,
or optimality of the selected instruction stream follows from the trace.

## Competitor assumptions and convergence

The normal `--gap` run ends with an [assumption ledger](ASSUMPTIONS.md).
It is a theorem-based case study, not an estimate of the current executable's
remaining speedup. Regenerate the section alone from the checkout root:

```sh
lake build FormLang.Experiments.MyersLedger
lake env lean --run experiments/levenshtein/gap/Assumptions.lean
scripts/check-proof.py FormLang/BoundLedger.lean FormLang/Experiments/MyersLedger.lean
```

[BoundLedger](../../../FormLang/BoundLedger.lean) supplies [auditable](../../../docs/ASSUMPTION-AUDITS.md)
proof rules over `Meets`, `LowerBound`, `OptimalIn`, `Claim` and `Impl.Complete`:

* Each rule is a predicate on programs, not a name-based permission. A valid
  lower bound and a cheaper correct program imply at least one rule fails.
* `minimize` needs help from a proof-producing resolver. Drop a rule only with
  a proof of the bound for the expanded class. Keep one only if a cheaper
  correct counterexample satisfies the other rules. An unresolved decision
  returns `none`, never a minimality claim. `Reduced.irredundant` excludes
  all proper subsets of the resulting set, not alternate predicates or a
  smaller set obtained by a different deletion order.
* `Bracket` fixes the interface, specification and restrictions. A correct
  incumbent and a valid floor give an upper bound on possible savings. A
  zero gap gives `OptimalIn`. Removing all rules gives `Optimal` **at this
  interface**. `transferClaim` still records the lower-layer completeness
  obligation. Worst-case bounds are not substitutes for pointwise floors.
* `narrows` requires nonincreasing upper and nondecreasing lower bounds in
  one scope. `convergence` is conditional on strictly reducing a positive
  integer gap at a fixed state and resource. It does not guarantee discovery
  of an improvement or global termination.

[MyersLedger](../../../FormLang/Experiments/MyersLedger.lean) has two distinct
examples. The existing `Schedule` interface needs no extra restrictions on
competitors, but still requires fresh outputs and charges one round per four
results. The separate radius model charges a fresh complete nine-word table
at nine times the sum of twelve tile widths. Each tile covers columns from
`max(0,64*b-r)` to `min(750,64*b+64+r)` (exclusive). The full-grid restriction
is equivalent to radius at least 704. A smaller correct radius disproves its
necessity. At radius 374, any distance below 750 is at most 749, within the
proved budget `2*r+1`. If the distance is exactly 750, the kept main diagonal
already attains that score. No enumeration of byte strings is involved.

The model permits free guards and includes duplicate words. It needs at least
one table-producing operation, and an adaptive program can select radius zero
on all-equal inputs. Hence 6,750 is the best **constant** lower bound valid on
every input in that model. It is not the optimum on the measured words or a
lower bound on arbitrary CPU implementations. The theorem report does not
alter the timed kernels or the competitor set of historical certificates.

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
