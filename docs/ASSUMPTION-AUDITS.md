# Reviewing a Form performance guarantee

`import FormLang` exposes `Claim.audit`, `BoundLedger.Bound.audit` and
`FnEvidence.audit`. Start with the actual statement to be guaranteed. Fix the
interface, specification, resources and lower bound before reviewing rules.

```lean
import FormLang
open FormLang FormLang.BoundLedger FormLang.Levenshtein.Schedule

def candidates : List (Rule iface) :=
  [⟨"Use our schedule", fun q => q = body⟩]

theorem floorWith (rs : List (Rule iface)) : Bound spec rs exactCost :=
  fun q ok _ => lower_bound q ok

#eval (floorWith candidates).audit                  -- unresolved
#eval (floorWith candidates).claim.audit            -- unresolved
#eval schedule.toFnEvidence.audit candidates        -- unnecessary

def reviewer : Reviewer (I := iface) spec exactCost :=
  fun _ rest _ => .unnecessary (floorWith rest)

#eval (floorWith candidates).audit reviewer         -- unnecessary
#eval (reviewer.reduce (floorWith candidates)).map (·.rules.length)  -- some 0
```

The first two calls have no review evidence. The function already has a
`LowerBound` against every correct program on this interface. Form can therefore
prove any *additional* competitor rule unnecessary for that bound. It cannot
infer the same about the interface's four-result limit or the required output.

## Evidence, not labels

| Status | `Bound` review of a single occurrence | `Claim` review at an index |
|---|---|---|
| `unresolved` | No evidence supplied | No evidence supplied |
| `necessary` | A correct, cheaper program satisfying all remaining rules, with state and resource | All other assumptions hold and the conclusion is false |
| `unnecessary` | The same bound with this occurrence removed | The remaining ledger implies the conclusion |
| `environmental source` | Every correct program satisfies this predicate | The actual assumption holds |

An environmental review also requires a nonempty source label. The label is
provenance, never evidence. Lean checks the proposition, not the accuracy of
an external specification or its transcription. An unproved hardware contract
stays unresolved. Converting a restricted bound to `Bound.claim` changes the
question: its conclusion is the *unrestricted* floor and its entries assert
universal admission. Review competitor necessity on the bound itself.

Reports preserve order and repeated names. `Bound.audit_names` and
`Claim.audit_count` check coverage. A review is a proof-bearing value, not a
search oracle. A noncomputable reviewer can support a theorem but not `#eval`.

## Removing rules

Two equivalent restrictions can each be redundant in the presence of the
other. Do not delete every `unnecessary` row at once. `Reviewer.reduce` checks
again after each deletion, returns `none` on unresolved evidence, and otherwise
returns a valid bound whose retained rules each have a counterexample to
removal. `Reduced.irredundant` is inclusion minimality, not minimum cardinality.
This never upgrades a model guarantee to a CPU guarantee or weakens the proofs
required by `Fn`. There is no automatic discovery of unstated model assumptions.

## Checks

```sh
lake build FormLang FormLang.Experiments.MyersLedger
scripts/check-proof.py scripts/BoundLedger.lean FormLang/Experiments/MyersLedger.lean
lake env lean --run experiments/levenshtein/gap/Assumptions.lean
```

See the [compiled checks](../scripts/BoundLedger.lean) and the
[benchmark ledger](../experiments/levenshtein/gap/ASSUMPTIONS.md).
