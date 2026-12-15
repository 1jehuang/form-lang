# Native Form cost and optimality proofs

Check these proof-only roots separately from the repository root:

```sh
for module in Optimal Gap Pareto Stack Properties Lemmas; do
  scripts/native-build.py --check "FormLang/$module.form" || exit 1
done
```

Each invocation runs the native parser and dependent term checker in RV64
QEMU on the root and its imports. No Lean proof oracle or native executable
output is involved. Source size and normalization fuel apply to the entire
import closure. The six roots are not one combined module.

## Contracts and representations

`Core.form` uses operation type `O`, state type `S` and a small charge
carrier `C`. `Run A S C` interprets a program of type `A` as a `Step S C`.
For a Core interface use `A = Prog O S` and `run = exec O S C zero add ops`.
`OptimalExec` and `CompleteExec` are precisely those specializations.

* `Meets` checks every start state. `Optimal` requires correctness and a
  lower bound against **every** correct rival on **each** start state.
  `Complete` requires a surjective abstraction and, for each lower program,
  a single upper program with the same abstract effect and no greater cost
  at every concrete start. Its witness is chosen before the start state.
  Exact compilation alone does not imply completeness.
* `Prog`, `Bool` and `Count` are encoded folds, not inductive kernel
  primitives. `Built` supplies `FoldRel` via `fold_rel` for all five program
  constructors, using `IsBool` for each guard result and `IsCount` for each
  repetition count. Structural theorems use that evidence, not an assumption
  that arbitrary functions are generated programs. Compilation requires it
  for the subject and for operation programs that are compiled again.
  Competitor quantifiers range over the full declared program carrier, not
  just generated compiler outputs or rivals supplying `FoldRel`.
* `Cost R` is a vector `R -> Count`, in a higher universe than `C`.
  A model gives `view : C -> Cost R`. `ObsLE` compares all coordinates.
  `Counts`, `ReadsAdd` and `EqCost R (view zero) (zeroCost R)` specify
  generated counts, pointwise addition and the zero observation. `Cost.form`
  proves `obs_refl`, `obs_trans`, `obs_mono` and `obs_right_zero` for use
  with `Order.form`. Neither a total order on vectors nor injectivity
  of `view` is assumed. `EqCost` is pointwise equality, not an axiom of
  function extensionality. Exact simulation compares the original charges.

## Lean correspondence

| Native root | Results and scope |
| --- | --- |
| `Optimal` | `not_complete_of_distinguishable` refutes completeness when a lower program exposes hidden state. `optimal_transfer` uses exact post and cost equality for the subject. `optimal_compile` uses `Compiles` from `Refine`. `complete_comp` composes the two rival witnesses, and `optimal_on_machine` compiles the composed implementation from two per-operation `Exact` proofs. `seqC_mono`, `iterC_mono`, `exec_mono` and `bound_preserved` retain state-dependent costs and bounds. |
| `Gap` | `optimal_of_gap_zero`, `gap_vs_any`, `gap_transfer` and `gap_compile`. The measured gap transfers by exact cost without completeness. `LowerBound`, `lowerBound_of_optimal` and `lowerBound_transfer` are already in `Optimal`, where the last theorem uses completeness. |
| `Pareto` | `instance_of_optimal` and `instance_to_optimal` give the zero-gap equivalence. `instance_of_gap` compares on each input. `pareto_of_optimal`, `pareto_transfer` and `pareto_compile` use a strict improvement on an existentially chosen resource and non-increase on every resource. `optimal_in_of_optimal` and `optimal_in_univ` handle design classes. `conditionalOptimal` returns a `Claim` from `Claims` on a singleton ledger, never the unconditioned conclusion. |
| `Stack` | `tower_base` is the identity layer (`id_exact`, `id_complete`). `tower_cons` takes per-operation exactness, program generation evidence and completeness. The flattened abstraction and code are computed as tower indices. `flatten` proves `Compiles` by induction using `sim_trans` and `compile_fold_rel`. `flatten_complete` and `flatten_fold_rel` give completeness and generated-code eligibility. `tower_optimal_on_machine` and `cost_on_machine` apply at arbitrary finite depth. |
| `Properties` | `deterministic` compares the whole continuation result, and `total` exhibits that result. `pair_step` and `total_pair` additionally show that pair-returning primitive steps give every continuation the same state and cost. `exec_rule` lifts a property of those observations from operations, skip and sequencing through branches and repetition. |
| `Lemmas` | `zero_preserves` applies to any reflexive, transitive relation. `dominated_charges` works directly on additive measurements of `C`. `dominated` specializes to arbitrary natural-valued additive vector measures. `additive_get` and `additive_add` prove closure for resource projections and sums. The vector laws respect `EqCost` representatives of zero and addition. |

These are proofs in the native encodings, not a mechanized equivalence of
Form and Lean kernels. They do not supply a machine cost model, completeness
witness, lower bound or a proof of any ledger conjecture for a deployment.

## One-layer client

The following is a complete sibling module importing `Optimal`. It derives
optimality of the actual compiled program from the per-operation obligation,
without assuming the compiled program is already exact.

```text
import Optimal

theorem optimal_impl : forall (O : Type) (S : Type) (L : Type) (T : Type) (C : Type)
    (zero : C) (add : C -> C -> C) (le : C -> C -> Prop) (abs : T -> S) (code : O -> Prog L T)
    (upper : O -> Step S C) (lower : L -> Step T C), TransLE C le ->
    Exact O S L T C abs code upper (exec L T C zero add lower) ->
    CompleteExec O S L T C zero add le abs upper lower -> forall (spec : Spec S) (p : Prog O S),
    FoldRel O S p -> OptimalExec O S C zero add le upper spec p ->
    OptimalExec L T C zero add le lower (pull S T abs spec) (compile O S L T abs code p)
  by term fun (O : Type) (S : Type) (L : Type) (T : Type) (C : Type)
    (zero : C) (add : C -> C -> C) (le : C -> C -> Prop) (abs : T -> S) (code : O -> Prog L T)
    (upper : O -> Step S C) (lower : L -> Step T C) (tr : TransLE C le)
    (ex : Exact O S L T C abs code upper (exec L T C zero add lower)) =>
    optimal_compile O S L T C le abs (compile O S L T abs code)
      (exec O S C zero add upper) (exec L T C zero add lower) tr
      (compile_sim O S L T C zero add abs code upper lower ex)
```

## Constructor check

This independent sibling checks that adding the identity implementation to
`base` computes the identity abstraction and the original operation code.
It uses the constructors, not a postulated `Tower` inhabitant.

```text
import Stack

theorem identity_stack : forall (M : Type) (U : Type) (C : Type) (zero : C) (add : C -> C -> C)
    (le : C -> C -> Prop) (low : M -> Step U C), ReflLE C le ->
    Tower M U C zero add le low M U low (idAbs U) (op M U)
  by term fun (M : Type) (U : Type) (C : Type) (zero : C) (add : C -> C -> C)
    (le : C -> C -> Prop) (low : M -> Step U C) (r : ReflLE C le) =>
    tower_cons M U C zero add le low M U M U low low (idAbs U) (op M U) (idAbs U) (op M U)
      (fun (m : M) => fold_rel M U (op M U m) (built_op M U m))
      (id_exact M U C zero add low) (id_complete (Prog M U) U C le (exec M U C zero add low) r)
      (tower_base M U C zero add le low)
```
