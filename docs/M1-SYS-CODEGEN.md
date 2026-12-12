# M1: Sys-native stage-1 code generation

`FormLang/Stage2/SysCodegen.lean` constructs the complete verified Stage1 compiler using the high-level `Sys` API. It ports the scanner, input copy, worklist stack, instruction emitter and all five statement cases. It does not embed `SelfHost.Stage1.stage1`, compile a quoted `Stmt`, or emit a prebuilt program.

## Construction and contract

Arithmetic uses `Sys.setImm`, `Sys.setAdd` and `Sys.setSub`. Memory stores use `Sys.store`, branches use `Sys.ifZero`, and loops use `Sys.whileNz`. The local `setLoad` helper supplies an in-place load using one primitive `.basic (.ld ...)`. Existing ABI registers are named through `Sys.arg`. No fresh register allocation is needed.

`thenBlock` collects two independently generated blocks using `Sys.block` and emits their sequence. This preserves the original explicit right-associated block structure, rather than merely obtaining observational equivalence. Its only compound emission is `.seq a b`, where both children have just been generated from the high-level source.

Public API in namespace `FormLang.Stage2.SysCodegen`:

- `codegen : Sys.Sys Unit`, also named `stage1`.
- `codegen_gen (base : Nat := 16)`: `Sys.gen codegen base = SelfHost.Stage1.stage1`, for every allocator base.
- `codegen_run n`: the complete generator state is `((), ⟨n, SelfHost.Stage1.stage1⟩)` when started from `⟨n, .skip⟩`. This is the compositional interface for a Sys-native pipeline.
- `codegen_spec`: `CompilerSpec (Sys.gen codegen)`, inherited from the existing all-input termination and exact output proof.
- `codegen_image`: equality of the complete assembled images of the Sys and manual Stage1 constructions.
- `codegen_fixpoint`: on its own serialized generated source, the Sys compiler terminates and writes exactly its own complete assembled machine image.

The equality is over the whole source tree. Consequently existing execution, cost, machine compilation and bootstrap theorems transport without a new trusted compiler. Compositional generator-state lemmas establish each macro's exact emitted tree, avoiding the exponential reduction of a monolithic `rfl` over the state monad. There are no new axioms or `sorry` declarations.

## Validation

```sh
lake build FormLang.Stage2.SysCodegen
python3 scripts/check-proof.py FormLang/Stage2/SysCodegen.lean scripts/SysCodegen.lean
lake env lean --run scripts/SysCodegen.lean
```

The regression script checks the public equality and compiler contract, audits theorem axioms, and executes the generated compiler through the sound `Stmt` interpreter on eight source programs. The samples cover basic instructions, sequencing, both control-flow forms, empty and nonempty assembly, negative jumps, and nested mixed syntax. Exact output words are compared with `assemble (compile source)`.

Observed validation: the module build, proof checker and all eight interpreter samples pass. The axiom audit reports `propext` for emitted equality and the existing standard `propext`, `Classical.choice`, and `Quot.sound` dependencies for the inherited compiler and fixed-point theorems. No `sorryAx` or project-specific axiom is introduced.

This module addresses code generation only. Text parsing, syntax rejection, the frontend port and pipeline wiring are separate contracts. The universal compiler and self-image claims are proofs, not conclusions inferred from the finite interpreter tests.
