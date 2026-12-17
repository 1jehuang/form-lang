# Interpret Levenshtein resource gaps

From the checkout root with the [native prerequisites and fixtures](../README.md)
and GNU objdump, run on an allowed CPU. Keep new reports separate from the
archived [72-word trace](REPORT.md) and [88-word control](HOLDOUT.md).

```sh
p=experiments/levenshtein
taskset -c 3 "$p/run.sh" levenshtein-words.txt --gap > report.md
taskset -c 3 "$p/run.sh" input.txt --gap > holdout.md
python3 -m unittest discover -s "$p/gap"
```

`--gap` times the normal binary first. A second binary wraps the same
assembled kernels and checks every pair against scalar DP. [report.py](report.py)
requires matching traces across surfaces and matches timing rows by session,
input digest, CPU, revision and validation. It expands disassembled paths,
checking branches, profile loads and carry moves against dispatch. Logs alone
cannot reconstruct this. These are layout-dependent checks, not Lean proofs
of the ABI, instruction semantics or elapsed time.

The six traces successively enable clipping, alphabet certificates, the
right frontier, staggered streams and the left cut over a full-sweep control.
Retries count. Staggering conserves work per lane width. Both edge changes
must preserve call counts. The 72-word trace dropped from 184,613 to 146,607
vector block-steps, the 88-word trace from 934,613 to 663,551. Clipping can
abandon old carries and initialize new ones. C++ planning, profiles, scans
and output are timed but excluded from assembly counts. Left-scan reads
are listed separately. Operand widths do not measure cache or DRAM traffic.

## Which floor applies?

**Full control only.** [MyersGap](../../../FormLang/Experiments/MyersGap.lean)
excludes repeated-byte pairs and requires independent complete sweeps for
all others. For pattern length `a` and text length `b`, charge:

* `B = padded(a) * b` bit updates (pad to 16, 32, then multiples of 64),
  capacity 256 per step.
* `H = (ceil(a/64)-1) * b` lane handoffs, capacity four per transfer.
  Both signs travel together. Register fusion still counts.
* `B + 64H` or `3252B + 1782*64H`, capacity 256. The latter uses empirical
  four-stream [calibration](../weighted/calibration.txt), not cycle bounds.
  Refit with `python3 experiments/levenshtein/weighted/fit.py < experiments/levenshtein/weighted/calibration.txt`.

For each objective, sum the cheaper orientation per pair, divide by capacity
and round up **once**. This permits perfect repacking. The fixed-direction
column requires the shorter pattern. `certify` rejects smaller counts and
proves tightness in this relaxation. Gaps cap removable work, not expected
savings. Do not add them: optimal orientations can differ. Clipping, sharing
and new shortcuts escape the model.

**Fixed active trace only.** [TraceCapacity](../../../FormLang/Hardware/TraceCapacity.lean)
proves `max ceil(demand/cap)` exact for independently filled slot budgets,
not a legal x86 schedule. Try alternative `demand:positive-width` assumptions:

```sh
lake build FormLang.Hardware.TraceCapacity
lake env lean --run experiments/levenshtein/gap/Capacity.lean 3328040:8 14632288:128
```

Default caps are illustrative, not Intel specifications. `world_floor`
requires justified counts and capacities in matching units over the same
window, including any work issued earlier or buffered later. Instructions
are not retirement slots or micro-ops. No unrestricted CPU floor follows.

## Assumption ledger

```sh
lake build FormLang.Experiments.MyersLedger
lake env lean --run experiments/levenshtein/gap/Assumptions.lean
scripts/check-proof.py FormLang/BoundLedger.lean FormLang/Experiments/MyersLedger.lean
```

[BoundLedger](../../../FormLang/BoundLedger.lean) drops a restriction only
with proof for the larger class and retains one with a cheaper correct
counterexample satisfying the others. Unresolved minimization returns `none`.
Irredundant does not mean fewest rules. A shrinking integer gap implies
convergence only for strict progress in one fixed scope. Removing extra
rules does not erase interface limits or establish machine cost completeness.

[MyersLedger](../../../FormLang/Experiments/MyersLedger.lean) separates:

* **Materialization:** 36 fresh results at most four per round require nine
  rounds without prescribing order or banning repeats. [MyersOracle.nine](../../../FormLang/Levenshtein/Oracle.lean)
  independently forces nine worst-case rounds for distinct nonconstant
  equal-length words of length ≥3 with *only* pair-distance queries. Raw
  byte access is different.
* **One radius per table:** nine 750-byte words, nine sweeps of twelve
  64-row tiles. Full grid (`r ≥ 704`) costs 81,000 steps. Correct radii 375
  and 374 cost 63,639 and 63,540. At 374 a better-than-diagonal score is
  ≤749 and cannot leave and return. Free adaptive guards can choose zero
  on all-equal input, making 6,750 the sharp *uniform* floor, not the
  optimum on the measured words.

## Fixed-length matrix

```bash
lake build FormLang.Experiments.{MyersSkew,MatrixReads,MatrixWidth}
scripts/check-proof.py FormLang/Experiments/Matrix{Reads,Escape,Cell,Band,Sensitivity,Circuit,Width,Traffic}.lean
python3 experiments/levenshtein/gap/matrix_bounds.py levenshtein-words.txt
```

The [script](matrix_bounds.py) checks digest and lengths against
[MatrixReads](../../../FormLang/Experiments/MatrixReads.lean). Contents are
arbitrary. The all-zero request needs all 9,687 original positions even to
determine the checksum: changing one byte increases a distance to another
at least as long and decreases none. Deterministic adaptive byte queries
with free computation attain this worst case by reading once.
[MatrixTraffic](../../../FormLang/Experiments/MatrixTraffic.lean) permits
`k` observations covering ≤`w` positions each after preprocessing covering
≤`p` iff `p + k*w ≥ 9687`. Covered coordinates must determine the answer,
including summaries. At width 32, 22 prepaid positions still require 303
observations, 23 allow 302. This is not a load count.

**Analytical scalar circuit interval: 12,242 to 190,331,515 gates.** Return
all distances with straight-line UInt16 inequality, addition and minimum,
free byte inputs, constants and reuse. No branches, tables or SIMD.

* Upper: factor each cell as `min(1+min(up,left),diag+(x!=y))`. For lengths
  `a ≤ b`, `k=ceil(a/2)`, omit `k(k-1)` corner cells per pair outside the
  [safe margins](../../../FormLang/Experiments/MatrixBand.lean), substituting
  delete-then-insert costs. Five gates × 38,066,303 cells replace six ×
  44,238,515. Lean checks recurrence and arithmetic, not circuit unrolling.
* Lower: connecting all byte supports takes 9,686 binary merges. For lengths
  `3 ≤ n ≤ m`, link positions where varying two bytes realizes `m-1` on
  agreement and `m` otherwise. Offsets `0..m-n` allow a sole match amid
  distinct fillers. At equal lengths add adjacent edges with one other
  fixed match shifted by one: two matches repay the shift and save one.
  This connects each pair's support. No allowed gate on separated inputs
  produces that checkerboard, so 2,556 distinct outputs cost extra.
  [MatrixCircuit](../../../FormLang/Experiments/MatrixCircuit.lean) proves
  the conditional count and gate obstruction, [MatrixSensitivity](../../../FormLang/Experiments/MatrixSensitivity.lean)
  the support facts. Graph construction and numerical instantiation remain
  analytical. A whole-word distance primitive would need only 2,556 calls.

See the separate [release contracts](../../../docs/LEVENSHTEIN-RELEASE.md)
and [Lean reference](../../../docs/LEAN-REFERENCE.md).
