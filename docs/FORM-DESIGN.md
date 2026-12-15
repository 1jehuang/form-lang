# Native design contracts

Check the whole dependency chain with `./form --check FormLang/DesignExamples.form`.
Each `FormLang/Design*.form` is also a separate checkable endpoint. No new
primitive, axiom, language construct or alternative execution semantics is used.
`Compiler.language_complete`, `CompilerOptimal.optimal_on_isa` and the
`SelfHostCost` and `SelfHostExact` results remain the completeness and optimality
interfaces. In particular the optimality comparison is over `WireStmt` and
`Packed` rivals meeting the same total specification, not arbitrary inhabitants
of function types. Costs are ISA vectors, not cycle counts.

## Progress and charging

* `DesignProgress.progress` constructs a final state, vector, `Eval` and
  postcondition for `Structured` terms (basic, sequence and conditional).
  Use `dDone` for plain existence. `readyD` computes a precondition by composing
  `execB` updates and selecting the taken arm with `ZeroReg` or `NZReg` evidence.
  It does not ask for an `Eval`, a cost or a termination witness. The choice
  matters because native register reads are predicates, not decidable naturals.
  There is no global excluded-middle or totality hypothesis. `d_progress` takes
  the zero arm after overwriting a nonzero register.
* `Design.stepI_instr` proves one instruction per generated `WireInstr` action.
  `no_free_lunch` proves a generated, strictly positive instruction count on
  every `Eval` with `AsmFree`, including loops. This test excludes assembly and
  requires `WireBasic` leaves. `d_fake_run` shows why: `IsStmt` alone allows a
  zero-cost transformer with a genuine fence encoding. The proof uses actual
  `bcost`, not a claim that the encoding determines arbitrary actions.

## Store checker

`DesignStore.test_store` decides `storeFree` for every `WireStmt`. `DChoice`
is a constructive yes/no eliminator in Prop, not a host Boolean or an external
oracle. `test_image` traverses the generated `Image` with `HasWire` evidence,
including both parts of each join. Basic stores and all legal subword stores
fail. `checker_both` composes decision procedures and their soundness proofs.
Rejection means failure of this conservative syntax test, not proof that a
store occurs. Both branches and each loop body are checked even when dead.

`storeChecker` uses `Eval` induction and `steps_noStore` uses actual fetched
edges, including arbitrary jumps. Soundness itself does not require `WireStmt`.
`compile_clean` proves every cell of the entire generated image is clean, so
`machine_noStore` needs `IsStmt` but not `AsmWF`, even if a jump escapes its
inline block. `self_hosted_noStore` requires `CompilerSpec`, `WireStmt`,
`storeFree` and `InputAt`. It supplies a build and forward simulation, and
proves zero stores for **every** `BinaryRun` from the build's output memory
via `binary_to_machine`. This is neither a proof of `CompilerSpec` nor a
restriction on stores by the compiler. The property is the store component
of the actual cost, not memory preservation for arbitrary non-wire actions.

## Rewriting and graph equality

`DesignRewrite.upd_upd` proves both directions of membership at every key
and value for an overwritten bank, even for partial or multivalued graphs.
`dse` and `machine_dse` compare `li r m` with `li r n; li r m`. For any two
runs from the same input they prove agreement on **all register and memory
reads**, `LeV` on all five components, and exactly one instruction saved.
`eval_basic` and `twice_run` supply runs for every input, and `compile_run`
transfers them. `machine_dse` uses `Backward.compile_complete` with explicit
formation proofs. These results do not require extensionality.

`DesignRefine.dse_exact` alone upgrades this rewrite to the exact same
`MSt` endpoint in `Refines` by taking `BankExt` as a parameter: for all banks
`a,b`, pointwise logical equivalence implies `P a -> P b` for every predicate
`P : Regs -> Prop`. This stronger substitution principle is **not** proved
or installed as an axiom. It is not assumed by `refines_refl`, `refines_trans`
or `refines_seq`. Sequence congruence uses `AsmWF` for both reduced operands
for trace splitting, and `GeneratedCosts` for the reduced left operand
(`IsCount` for all five cost projections of each run) for monotone addition.
`assign_generated` discharges this for assignments. `d_context` illustrates
exact DSE under sequencing, explicitly conditional on `BankExt`.

## Controls

`DesignExamples` includes a loop executing singleton inline assembly once,
then exiting. It constructs source and compiled runs from an all-one register
bank, checks four instructions and zero stores, and applies the certified
decision. It also constructs both compiled DSE runs. Negative theorems reject
a loop containing a store, a subword store in one arm, a storing assembly
cell, a forged free basic, reverse cost order and eliminating a write to a
different register. In separate scratch checks the host rejected all four
invalid proof substitutions: `d_loop_clean` for storing assembly, three
instead of four loop instructions, `twice_le` for the reverse inequality,
and the state agreement from `d_saving` for the wrong-register variant.
