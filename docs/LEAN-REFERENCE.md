# Lean reference proofs

Use [FormLang](../FormLang.lean) to check the reference models. A Lean result
is not automatically a [native Form proof](FORM-HOST.md#follow-a-proof), a claim about
physical hardware or [permission to publish](RUNTIME-RELEASE.md).

## Building and checking proofs

From the repository root with [the pinned Lean toolchain](../lean-toolchain):

```sh
lake build
lake env lean Audit.lean
scripts/check-proof.py FormLang/Sys/Tso.lean
```

[Audit.lean](../Audit.lean) **prints** axiom dependencies of selected results.
Inspect them for `sorryAx` and anything beyond `propext`, `Classical.choice`
and `Quot.sound`. It enforces that allowlist for the two statistics namespaces.
[Levenshtein](../FormLang/Levenshtein.lean) enforces it on its listed roots
during the build. Neither check validates the models' premises.

After building imports, substitute your edited files in the last command.
It times proof commands synchronously, warns at 500 ms and flags times over
2 s. `--profile` also reports 100 to 499 ms proofs. These are checker times, not program
costs. Build experiments explicitly, outside the normal import graph.

For reproducible comparisons see [RV64 IPC](../pilot/ipc-roundtrip/README.md),
[x86 leaves and timing](../pilot/x86/README.md), [instruction fusion](../pilot/x86/README.md#instruction-fusion),
[UTF-8](../experiments/utf8/README.md) and [edit distance](../experiments/levenshtein/README.md).
Keep measurements separate from proved bounds.

## Costs and refinement

Start with the interface, preconditions, observation and competitors.
[Core](../FormLang/Core.lean) threads state through operations and adds
resource vectors pointwise (`cost_seq`). `Impl.compile_sim` preserves the
abstract result and exact cost. That alone does **not** transfer optimality.
[Impl.Complete](../FormLang/Optimal.lean) requires every abstract state to
be represented and every lower program to have an upper counterpart with
the same visible effect at no greater cost. `Impl.optimal_transfer` and
`Tower.optimal_on_machine` use this extra hypothesis. Hiding a useful choice
can break it, as in [Tradeoff](../FormLang/Tradeoff.lean).

For a [certified function](../FormLang/Surface.lean), prove correctness and
exact cost, then show either that the cost attains a valid lower bound on
every resource (`Fn I .full`) or that no correct rival dominates it
(`.pareto`). `FnEvidence` alone is insufficient. Try `potential_bound` for
a floor or `WithinGap` for a residual gap. Include crossing costs and pass
hypotheses before using [shipped_optimal](../FormLang/Boundary.lean).
[Distance and AVX2](LEVENSHTEIN-RELEASE.md) illustrate why floors on distinct
interfaces do not add up to a whole-program minimum.

## Assumption audits

Use [Bound.audit](../FormLang/BoundLedger.lean) on a restricted lower bound
and `Claim.audit` on a logical implication. They check supplied evidence
per occurrence, including repeated names. Without evidence the status is
`unresolved`.

| Status | Removing one competitor rule | Removing one claim premise |
|---|---|---|
| `necessary` | A correct rival obeys the other rules and beats the floor in some state and resource | The others hold but the conclusion fails |
| `unnecessary` | The floor still holds | The others imply the conclusion |
| `environmental` | Every correct program satisfies the rule | The premise holds |

A nonempty environmental source label records provenance, not fidelity.
`Bound.claim` asks about the **unrestricted** floor under universal admission,
not the necessity of a restriction. `FnEvidence.audit` can dismiss extra
rules given an unrestricted bound, not limits built into the interface.
Use `Reviewer.reduce` rather than deleting all redundant rules together.
It rechecks after each deletion and returns `none` for unresolved evidence.
`Reduced.irredundant` means inclusion-minimal, not fewest rules.

Run the [review examples](../scripts/BoundLedger.lean) and
[benchmark audit](../experiments/levenshtein/gap/README.md#assumption-ledger):

```sh
lake build FormLang FormLang.Experiments.MyersLedger
scripts/check-proof.py scripts/BoundLedger.lean FormLang/Experiments/MyersLedger.lean
lake env lean --run experiments/levenshtein/gap/Assumptions.lean
```

## Sys code generation

[Sys](../FormLang/Sys/Core.lean) runs Lean at compile time. `Eval` describes
the emitted `Stmt`, not the generator. Use `simp_cost` or the
[Std.Do bridge](../FormLang/Sys/Wp.lean) `sys_of_do` on straight-line code.
For a loop with `n` iterations and fixed body cost `c`, `while_exact` charges
`n * (brC + c + brC) + brC` given a decreasing invariant.
`sys_correct` uses `compile_correct` to preserve final state
and exact cost on the small `Isa`. [compile_iff](../FormLang/Backward.lean)
needs `AsmWF` for the reverse implication. [source_to_binary](../FormLang/Sys/Encode.lean)
uses a separate instruction image, not self-modifying code.

For disjoint buffers [bulkCopy_isa](../FormLang/Sys/Examples.lean) charges
`6 + 7n` instructions, `n` loads, `n` stores and `2n + 1` branches.
[bulkCopy_store_optimal](../FormLang/Sys/Lower.lean) proves the store floor
on hard inputs, not every input. The Sys snapshot's four instructions include
one load, store and flush each. The separate [ISA.Snapshot](../FormLang/Snapshot.lean)
uses a page table and TLB. `optimal_resources` excludes instructions and
requires `Needed`. Do not mix these models or infer
[tenant isolation](THEOREM.md) from compilation alone.

For the independent Lean and QEMU RV64 development compiler cross-check,
run `scripts/bootstrap.sh --check-reference` with the
[reference prerequisites](M1-IO.md#reproduce-from-the-checkout-root). Reproducing a
[native fixed point](M1-IO.md#native-fixed-point) is not a proof about
every host.

## Workload evidence

`import FormLang.Statistics` gives exact rational risk comparisons on finite
weighted laws with positive total weight. The caller justifies the population,
independence and provenance. Union bounds do not require independence.
[Qualified.guarantee](../FormLang/Statistics/Admission.lean) needs an existing
`Released` proof, fresh applicable evidence and a link to the objective
in every allowed world. It installs no monitor.

In [ServiceStatistics](../FormLang/Architecture/ServiceStatistics.lean),
`cost_bound` charges at most `19 * code.length + 1459` modeled instructions
for five compiled bodies given readiness and execution. `p99` and `disclosure`
bound the 99th percentile at 2,675 if at most 1% of the weight is on jobs
longer than 64 code words. This is the sole workload premise in the ledger.
Separately, `clean299` bounds the chance of a false
announcement at 5% for a rule that requires 299 short jobs in 299 independent
draws at the modeled rate. For this test 298 do not suffice. This is not posterior
confidence, a license for arbitrary stopping or a wall-time bound.

```sh
scripts/check-proof.py FormLang/Statistics/*.lean FormLang/Architecture/ServiceStatistics.lean
```
