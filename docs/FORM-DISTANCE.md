# Native Form distance and the grid port

Check the whole client with `./form --check FormLang/DistanceClients.form`.
`Distance` is the minimal score-certificate import, `DistanceUnique` adds
scalar equality, and `DistanceGrid` adds the run and cost results. The only
external Form import of this family is `TailDist` (including `TailCut`,
`TailScale`, `Cost`, arithmetic, order, Core and equality). No Lean theorem,
new axiom, profile or runtime assumption is used as a proof term.

## Data and observation

`DistanceData` takes a small alphabet `A : Type` and a selector
`e : A -> A -> SelectN`. `DEq A e` requires a `DecidesN (Eq A x y) (e x y)`
for **every** pair. On generated Count arguments it selects the first on
equality and the second on inequality. This is a client obligation, not an
oracle for a score. `DGenerated` is induction evidence for finite, unbounded
`dNil`/`dCons` spines. There is no postulate that all polymorphic folds are
lists. `d_length` proves that their lengths are generated Counts.

The scalar graph `DEdit A e xs ys n` has two length boundaries on generated
words and one rule with three smaller scalar derivations. For `x::xs` and
`y::ys` it uses

```
min (1 + edit xs (y::ys))
    (min (1 + edit (x::xs) ys) (e x y (edit xs ys) (1 + edit xs ys)))
```

`DMin` witnesses a selected operand and its comparison with the other one.
There is no row or schedule premise in this specification. `d_inputs` derives
generation from a derivation. `d_unique` proves any two derivations agree by
`EqN`, not just that one satisfying choice exists.

`DistanceRow` folds the target to a boundary or a relation between two rows.
`DAdvance` takes the old head, old diagonal and newly computed right neighbor.
`DRoll` folds the source from the suffix end using that relation, **not** the
scalar graph. `dScore` observes the resulting head by `EqN`. The row contract
is observational: `DValid` in `DistanceInvariant` covers every target suffix,
including the last boundary. It does not require equality of functions, a
particular storage representation, or canonical unused row tails. In
particular the default head of `dEnd` is zero. A malformed representation
indistinguishable on all observed cells need not be rejected. The constructive
witnesses build finite rows by `dPush`, with `DSpine` certifying the tail
projection used in that construction.

* `d_initial`, `d_advance`, `d_can_advance` prove boundary validity,
  preservation for every permitted advance, and existence of a next row.
* `d_roll_sound` proves all observed suffix cells satisfy the recurrence.
  `d_correct A e xs ys he hx hy n hrun` converts a score witness to `DEdit`.
  `d_total A e xs ys he hx hy Z k` supplies `k` with a generated result and
  a score witness, where `he` is `DEq` and `hx`, `hy` are `DGenerated`.
* `d_drop` restricts a rolling computation to the shorter target. Induction
  on the independent recurrence then proves `d_equal`: **every** scalar
  result equals **every** observed rolling result for the same words.

## The resource and competitors

`DistanceGap` represents pending letters by `DGap A src done k`. At zero the
completed word is the source. Each outer constructor leaves one more letter
pending, to be prepended to `done` next. Thus no reversed-list primitive is
needed. `d_shape` proves `k + length done = length src` for generated `done`,
and `d_gap_fresh` constructs a decomposition from an arbitrary generated source.

`DistanceRun` defines `DRun A e src ys permit done k row result cells` by
finite observed trace constructors. It is not a list of externally supplied
prices. Read is possible only at `src` with zero pending letters and returns
the row head for free. Terminal Next may stutter. Productive Next requires a
`DAdvance` witness, prepends a letter, consumes one pending row and charges
one target width. Restart requires `permit` and a decomposition of the same
source, returns to the same target's boundary at no charge, and discards
progress. An inhabited `permit` admits arbitrary restarts. `VoidP` describes
Next-only runs. No guard language is required to choose the next operation:
the lower bound quantifies over all these finite traces, including choices
based on the input. Nonterminating behavior does not exhibit a read.

`DistanceGrid` independently counts one per `DCell` and zero at the boundary
in `DMetered`. `d_charge` and `d_charge_exact` prove both directions of the
width tariff on generated targets. The proved results are:

* `d_rows` constructs a Next-only attaining trace from **any** decomposition
  and valid row, with scalar result and exactly `k * length ys` cells. The
  same result has a trace for every permission. `d_fresh` specializes it to
  generated words and the initial boundary, giving the full length product.
* `d_exact` fixes this cost for every observed Next-only trace. `d_lower`
  proves `k * length ys <= cells` for every observed trace with generated
  target and completed word, without even requiring answer correctness.
  On Restart the proof uses `k <= length src`, not a claimed cost bound.
* `d_observed` derives scalar correctness for every observed run from a
  valid row with generated target and the equality decision.

Unlike Lean `Levenshtein/Distance.lean` and the recurrence in `Unary.lean`,
this is a relational native proof with constructive existence in Prop, not
an extracted `List UInt8 -> List UInt8 -> Nat` function or a Lean `Prog`/`Fn`
object. It does not implement byte decoding, Myers' specialization or a
compiler bridge. Initialization, boundary operations, control and storage are
free under this protocol. There is **no** unrestricted edit-distance lower
bound, storage bound, checker performance guarantee or hardware timing claim.

## Controls

`DistanceClients` checks the symbolic substitution case, refutes a score of
one on equal singleton inputs (`d_wrong_score`), and refutes a free 1×1 read
for any reported value even with restarts (`d_free_rejected`). Closed clients
use propositions as symbols and prove the local decision on the pair actually
read, **not** global decidability of propositions. `[1,0]` advances to `[0,1]`
on the matching pair. `d_wrong_row` refutes `[1,1]` and `d_wrong_boundary`
refutes `[0,0]`. `d_same_score` and `d_diff_score` give 0 and 1 respectively.
`d_once` includes a terminal stutter and costs one cell. `d_twice` discards
that progress with Restart and costs two for the same answer.

Separately observed checker controls: in scratch, importing `DistanceClients`
and ascribing the matching move to `[1,1]`, `d_once dTrue` to zero cells, or
`d_twice` to one cell each failed declaration type checking (exit 1). These
are mutation checks, not additional assumptions or universal proofs.
