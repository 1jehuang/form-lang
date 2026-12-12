# FormLang project workflow

When a design discussion yields a concrete claim, delegate the smallest useful proof, counterexample, or measurement to a scoped lane worker while the conversation continues. Do not duplicate active work. State the contract, assumptions, metric, and acceptance test. Report whether the result is proved, observed, or open.

## Proof feedback

Use `scripts/check-proof.py FILE.lean ...` instead of `lake env lean FILE.lean` for routine checks of changed proofs after building imports. Prefer reusable lemmas, induction and invariants for general claims, and explicit witnesses for existence. Keep inexpensive computation for finite cases and regression tests. If a proof repeatedly takes 500 ms or more, inspect it; above 2 s prioritize reformulation or explain why computation is appropriate. Do not weaken a claim to meet a timing target.

## One supported production path

- Ship finished, validated product changes on the normal path by default. Do not add feature flags, opt-in configs, or parallel implementations just because work started as an experiment. No separate promotion ceremony is required.

- Default new Lean experiments to `FormLang/Experiments/`, built explicitly. Do not import them from production modules or add them to `FormLang.lean` or a shipped executable's dependency graph. Keep native pilots and measurement harnesses separate from production builds.
- A successful experiment is evidence, not automatic promotion. Prefer proving a theorem about an existing interface to adding syntax, primitives, axioms, or public APIs. Do not use `sorry` or new axioms to meet an acceptance test.
- Keep useful counterexamples as regression tests, integrate validated improvements directly, recheck affected contracts, and retire redundant scaffolding. Report changes to public constructs and trusted assumptions.

## Hardware guarantees

For hardware work, name the objective, allowed competitors and environment. Tie restrictions on hardware behavior to a versioned specification or an explicit precondition. Leave other behavior open and prove guarantees for every allowed world. Do not convert measured timings, resource counts or guesses into hardware cycle guarantees. For release admission and contract review see `docs/RUNTIME-RELEASE.md`.
