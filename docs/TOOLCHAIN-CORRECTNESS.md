# Toolchain correctness

The goal is to connect the source and claims the user supplied to the file
the consumer actually runs. A compiler that always emits the same wrong
answer can reproduce itself. A checker that always says yes can pass a
positive test suite. Neither is sufficient evidence for this checklist.

Mark a row complete only for the named semantics, with a checked theorem or
an explicitly identified test for an observational row. Keep the execution
of the implementation separate from a model of its algorithm. See also the
[M1 parent checklist](COMPLETION.md#m1-self-hosting) and [host trust
boundary](FORM-HOST.md).

## Compiler

- [x] **C1.** On framed Sys input, the fetched compiler's validation agrees
  with `Front.parse` and the word bounds. Rejection clears both cursors.
  `NativeBootstrap.agreement` stops at backend entry on success.
- [x] **C2.** For ordinary scalar Sys lowerings that fit, the compiler
  produces the exact ELF. `NativeBootstrap.compile_file` and
  `compile_faithful` cover the loaded compiler, including unexecuted records.
- [ ] **C3.** For that same file, relate every safe terminating source
  evaluation to a decoded RV64 run and every such halt back to a source
  evaluation. Do not assume termination for the reverse direction. State
  the inline assembly, memory and arithmetic conditions.
- [ ] **C4.** Prove the named scalar parser and assembler, label resolution,
  scratch allocation, serialized output and proof erasure agree with their
  respective source contracts. Include malformed input and capacity errors.
- [ ] **C5.** Prove preservation through all production transformations,
  including vector planning, relocation and RVV payload emission. Specify
  wrapping, aliasing, memory faults and rejected programs. Do not extend a
  natural-number proof to wrapping arithmetic by implication.

## Proof checking

- [ ] **K1.** Prove the affine checker criterion for all input banks modulo
  2^64, including aliases and constants. Tie it to checked instruction and
  claim words and show that the lowered application realizes the equality.
- [ ] **K2.** Prove that a completed logical tactic stack entails the
  original goal in every interpretation, including an empty index domain.
  Check hypothesis scope, specialization, ledger induction and imports.
- [ ] **K3.** Derive declarative typing for every accepted dependent term
  and prove the mathematical soundness of those rules relative to an
  explicit trusted foundation. A derivation in the same calculus is not by
  itself a consistency proof. Independently check the library's witnesses.
- [ ] **K4.** Relate the actual parser, name resolution, imported claims,
  elaboration, action frames, memoization, compaction and kernel instructions
  to K1 through K3. Show the driver checks *all* claims about the same
  source, ISA and payload, and cannot publish after a failed proof.

## I/O and execution

- [ ] **F1 (M1.4).** Prove full input snapshots, byte packing, bounds,
  narrowing and exact readback, including empty and partial final words.
- [ ] **F2 (M1.4).** Show the production host's file operations implement
  exact single-file publication and preserve the previous destination on
  rejection. Include stale cursors, wrong identity, short reads/writes,
  failed close, readback mismatch and failed rename. State precisely which
  OS semantics are assumed. Crash durability is a different contract.
- [ ] **E1 (M1.5).** Compose successful publication with decoding and
  cold execution of the *installed bytes*, from loader and page tables to
  the actual monitor report and shutdown request. Include non-self programs.
- [ ] **E2 (M1.5).** Relate execution to physical byte RAM throughout the
  run, not just at entry and exit. Discharge address checks, including the
  UART exclusion, and specify trap delivery, device responses, memory
  interference and live translation. A request is not a device response.
- [ ] **E3.** Connect the Linux x86-64 host and the seed to the same
  end-to-end statement under an explicit environment contract. Distinguish
  reproducibility, trust in the initial checkout and seed authentication.

## Acceptance

Run the reference axiom audit over the transitive proof imports. Exercise
positive and negative controls against real compiler outputs. Independently
rebuild with `PATH='' ./form --bootstrap NEW_DIRECTORY`, then check the
library with that directory's `form3 --audit`. These are tests, not proofs
of equivalence between the two kernels or of execution on physical hardware.
