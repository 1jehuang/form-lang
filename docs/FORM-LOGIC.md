# The logic checker, in Form

`./form --check FormLang/LogicControls.form` checks the proof and both clients.
`LogicControls` imports `LogicClients`, then `Logic`, `LogicInvariant`,
`LogicGraph`, `LogicSyntax`, and the existing `Nat` closure. This concerns
`bootstrap/logic.form`, not the dependent Form kernel or the Lean model.

## Proved contract

```text
l_sound : forall (limit : Count) (R : LF) (W : LWire),
  LScoped lOut R -> LAccept limit R W -> LDerives lOut lEmpty R
```

This is soundness for the **decoded success graph**. The only root premise
is scope, not provability. The initial scope and context are empty. `limit`
is the common number of entries per universal. `LAccept` existentially hides
the final fresh counter and requires the stack to be empty after precisely
`W`. The independent target is the least natural deduction relation with
hypothesis, implication introduction and elimination, pairing, projections,
cut, and universal introduction and elimination. No new axiom, execution
oracle, profile, or decidability assumption is used.

`LTrace` is induction over *prefixes* of snoc lists of `(op,i,j)` triples.
The initial stack has just `R`. There is no successful action on an empty
stack. Each row below acts on the first goal `G`. Repeated formulas stand
for agreement of decoded nodes, not a proof-supplied type annotation.

| Triple | Guard and successor |
|---|---|
| `0,0,0` | `G = A -> B`. Append `A`, target `B`. |
| `1,0,0` | `G = A & B`. Stack `A` before `B` with identical inherited prefixes. |
| `2,i,0` | Slot `i` equals `G`. Pop exactly one goal. |
| `3,i,0` | Slot `i` is `A -> G`. Target `A`. |
| `4,i,0` | Slot `i` is `A & B`. Append `A` then `B`. |
| `5,i,j` | Slot `i` is `A -> B`, slot `j` is `A`. Append `B`. |
| `6,0,n+1` | `G` universal. Increment global `n`, extend this ancestry, target row `n+1` using the old `n`. |
| `7,i,j` | Slot `i` universal and `j` in this ancestry. Append row `j`. |

Every slot read requires `1 <= i <= d` at the current depth `d`. Both
universal operations require the row in `1..limit`. Each pending goal
retains its scope and the context prefix at its own depth. `lAdd` adds a
slot at `d+1`, preserving the old reads. Popping restores the saved prefix,
not the global counter. `lInst` folds a one-placeholder body, preserving
ordinary atoms and both binary constructors, replacing **every** bound
predicate occurrence with the supplied index. `LGenerated` excludes nested
binders and free indices in a universal body. `l_instantiate` proves scope
by induction on that grammar. `LScoped` tests free indices in every larger
scope, including the current one. It does not assert that arbitrary Form
functions of fold type were built by a parser.

`LTrack` proves simultaneously that the counter is natural, every pending
context and target is scoped, every live index is at most the global
counter, and solutions of all pending goals give a solution of the root.
`l_fresh` derives the generalization side condition from the bound. In
particular, scoping of assumptions is proved forward, not an extra guard
on `generalize`. `l_keep_At` uses the live-index proof both to preserve
scope and to eliminate the universal, then uses cut. Empty-stack finish
supplies the empty family of solutions. No nonempty index type is required.

## Clients and controls

* `l_id_accept` and `l_id`: `(forall x. P[x]) -> (forall y. P[y])` by
  `intro; generalize k; at 1 k; exact 2`. `l_row` also checks substitution
  through an implication and conjunction containing a fixed atom.
* `l_demo_accept` and `l_demo`: `(A & (A -> B)) -> B & B` by
  `intro; cases 1; split; mp 3 2; exact 4; apply 3; exact 2`. The right
  child starts back at depth three. Together the runs exercise all eight rows.
* `l_bad_exact` proves that **no** successful prefix ends with `exact 0`.
  `l_no_fourth` excludes reading slot four at depth three. `l_no_capture`
  refutes initial scope for `P[1] -> (forall y. P[y])`, even though a
  future generalization could receive the same numeral.
* `l_empty_model` interprets atoms as false and universals over the empty
  domain. Consequently `l_no_floor_leak` and `l_no_leak` exclude **all**
  wires for `(A -> A) & A` and `(forall x. A) -> ((forall y. A) & A)`.
  The latter would be vulnerable to reusing a left-child index on the right.

Observed with `./form --check`: all six modules checked individually. Six
one-change scratch copies of `LogicClients.form` exited 1: replace `lRight`
with `lNil` in the left exact step (`l_restore_run`), use `lOut` instead of
`lX` at specialization (`l_at_run`), change `lPX` to index two (`l_gen_run`),
pass zero instead of two to final exact (`l_id_accept`), supply membership
for two instead of one (`l_at_run`), or change the final wire triple from
`2,2,0` to `1,0,0` (`l_id_accept`). These are rejected proof witnesses,
not observations of machine-code rejection.

## Open correspondence obligations

The graph uses source-canonical tags and zero unused fields. It is not a
validator for adversarial word arrays. To apply it to published frames,
prove that `logic_source.form` parses and elaborates the intended statement
(including `Holds` and induction expansion), emits the indicated count and
triples, and yields a closed unfolded root. Relate interned pointers to
consistent formulas, including private atom identity after payload erasure,
acyclicity, relocation, and each memoized table read to `lInst`. Pointer
equality must imply agreement. The opposite direction would matter for
completeness, not this implication.

Separately prove that the physical checker on such frames refines `LTrace`:
word arithmetic, nonaliasing and bounds, stack and context prefix reads
and writes, ancestry links and traversal, failure latch, input exhaustion
and final verdict. This includes the source limits and initialization of
memory. No claim here connects raw bytes, compiled code, a seed, or the
actual machine verdict to the decoded graph. No timing or release admission
claim follows from these checks.
