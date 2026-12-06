# FormLang project workflow

When a design discussion yields a concrete claim, delegate the smallest useful proof, counterexample, or measurement to a scoped lane worker while the conversation continues. Do not duplicate active work. State the contract, assumptions, metric, and acceptance test. Report whether the result is proved, observed, or open.

## Keep experiments out of the shipped surface

- Default new Lean experiments to `FormLang/Experiments/`, built explicitly. Do not import them from production modules or add them to `FormLang.lean` or a shipped executable's dependency graph. Keep native pilots and measurement harnesses separate from production builds.
- A successful experiment is evidence, not automatic promotion. Prefer proving a theorem about an existing interface to adding syntax, primitives, axioms, or public APIs. Do not use `sorry` or new axioms to meet an acceptance test.
- To promote an experiment, name the real consumer, list the added public constructs and trusted assumptions, and explain why the existing surface is insufficient. Recheck the production build and affected contracts. Keep useful counterexamples as isolated regression tests; record and retire redundant scaffolding rather than accumulating variants.
