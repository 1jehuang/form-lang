# FormLang project workflow

When a design discussion yields a concrete claim, delegate the smallest useful proof, counterexample, or measurement to a scoped lane worker while the conversation continues. Do not duplicate active work. State the contract, assumptions, metric, and acceptance test. Report whether the result is proved, observed, or open.

## One supported production path

- Ship finished, validated product changes on the normal path by default. Do not add feature flags, opt-in configs, or parallel implementations just because work started as an experiment. No separate promotion ceremony is required.

- Default new Lean experiments to `FormLang/Experiments/`, built explicitly. Do not import them from production modules or add them to `FormLang.lean` or a shipped executable's dependency graph. Keep native pilots and measurement harnesses separate from production builds.
- A successful experiment is evidence, not automatic promotion. Prefer proving a theorem about an existing interface to adding syntax, primitives, axioms, or public APIs. Do not use `sorry` or new axioms to meet an acceptance test.
- Keep useful counterexamples as regression tests, integrate validated improvements directly, recheck affected contracts, and retire redundant scaffolding. Report changes to public constructs and trusted assumptions.
