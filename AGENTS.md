# FormLang project workflow

When a design discussion yields a concrete claim, delegate the smallest useful proof, counterexample, or measurement to a scoped lane worker while the conversation continues. Do not duplicate active work. State the contract, assumptions, metric, and acceptance test. Report whether the result is proved, observed, or open.

## Git: work on `master` by default

- Work directly on `master`. Don't create a branch per feature, task or agent. For parallel work, use the file claims below and scratch directories. Never switch a shared checkout out from under another writer.
- Use a separate branch only when explicitly requested or when isolation is necessary. Reconcile validated work with current `master` and verify it there before calling it done. If anything must stay off `master`, report where it is and why.

## Form end to end. Lean is frozen

Everything is built, proved and checked end to end in Form. Lean is frozen legacy: write no new Lean and do not extend existing Lean files. `scripts/check-lean-frozen.py` rejects any new or modified `.lean` file. The only allowed Lean change is deleting a file after its content is ported to Form, followed by `scripts/check-lean-frozen.py --prune`.

- If Form lacks a proving ability you need (tactic, inductive form, decision procedure, library lemma), add it to Form: extend the checker in `bootstrap/` or the Form library, add a regression and rejection test, and rebootstrap. Never fall back to Lean.
- Gates that still run `lake` are legacy cross-checks scheduled for porting (see `docs/COMPLETION.md` M5). Do not add new `lake` calls to scripts. Port a gate to Form when you touch it.
- New docs, examples and experiments describe and use Form. Mention Lean only as legacy being retired.

## Prove the implementation in Form

- Write required correctness proofs in Form (`.form`). Form must be able to check the entire proof chain without Lean. This applies to the compiler, proof checker, register allocator, machine-code generators and kernel, including memory management, scheduling and system calls.
- Link each proof to the implementation by construction. Use the actual declarations, instructions or emitted bytes from the same build. If a proof uses a model, prove its correspondence to the implementation in Form too. A theorem about a separate copy is not enough.
- The normal build must reject missing, stale or mismatched evidence before publishing an artifact as verified. Test this by changing the implementation to violate the claim and confirming rejection. Never count `--unverified` output as verified.
- Existing Lean is only a source of proofs to port. If Form cannot express or check a proof, improve Form and port the proof rather than weaken the claim. Keep existing checks intact until their Form replacement passes, and report any Lean-only obligation as open in Form.

## Balancing parallel work

- On a handoff, check live workers, outstanding jobs, commits and dirty paths before assigning anything. Reuse finished results. Give each writable file one owner.
- Serialize changes to the shared lane list, not the work. Seed ready lanes in one todo update or issue spawns one at a time. Check which assignments actually started before retrying a partial batch.
- For writable handoffs, give each disjoint file set one claim path under a coordinator-created `mktemp -d` in `$JCODE_SCRATCH_DIR`. The worker must win `mkdir "$claim"` (no `-p`) before editing. On a duplicate wake, report the existing claim and stop. Keep it through integration. Reassign under a fresh claim only after the previous writer has stopped and its changes are reconciled.
- Start the longest ready dependencies first. Size the pool by available CPU and memory, including each build's threads. Reserve capacity for integration. Keep dependent tasks queued until their inputs exist.
- Reassess on a handoff or blocker. Give a free slot the next independent check or split a slow lane at a stable interface. Do not create extra work just to occupy slots.
- Workers run scoped checks and report the API, evidence and remaining assumptions. The coordinator composes the results and runs shared builds, audit and emulator suites once per integrated change.

## Proof feedback

Check Form proof roots with `./form --check FILE.form` and run the affected production build.

Prefer reusable lemmas, induction and invariants for general claims, and explicit witnesses for existence. Keep inexpensive computation for finite cases and regression tests. If a proof repeatedly takes 500 ms or more, inspect it; above 2 s prioritize reformulation or explain why computation is appropriate. Do not weaken a claim to meet a timing target.

## One supported production path

- Ship finished, validated product changes on the normal path by default. Do not add feature flags, opt-in configs, or parallel implementations just because work started as an experiment. No separate promotion ceremony is required.

- Write experiments in Form and keep them out of production imports and shipped executables until validated. Keep native pilots and measurement harnesses separate from production builds.
- A successful experiment is evidence, not automatic promotion. Prefer proving a theorem about an existing interface to adding syntax, primitives, axioms, or public APIs. Do not use `sorry` or new axioms to meet an acceptance test.
- Keep useful counterexamples as regression tests, integrate validated improvements directly, recheck affected contracts, and retire redundant scaffolding. Report changes to public constructs and trusted assumptions.

## Hardware guarantees

For hardware work, name the objective, allowed competitors and environment. Tie restrictions on hardware behavior to a versioned specification or an explicit precondition. Leave other behavior open and prove guarantees for every allowed world. Do not convert measured timings, resource counts or guesses into hardware cycle guarantees. For release admission and contract review see `docs/RUNTIME-RELEASE.md`.
