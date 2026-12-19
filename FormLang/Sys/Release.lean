import FormLang.Sys.Core
import FormLang.Sys.Encode
import FormLang.Asm
import FormLang.Runtime

/-! One release gate for the portable systems and assembly surfaces.
The same partial packer must include any in-scope wrappers and linking.
Neither source-level cost preservation nor successful packing constructs a
release proof: the reviewed contract still quantifies over all artifacts. -/

namespace FormLang.Sys
open Isa FormLang.Runtime

variable (pack : List Nat → Option Artifact) (base : Nat) (a : Artifact)

theorem compile_gen_asm (code : List Instr) :
    compile (gen (asm code) base) = code := rfl

/-- Equality of successful images within the ISA grammar, not coverage of arbitrary bytes. -/
theorem emits_iff_isa :
    (∃ m : Sys Unit, pack (assemble (compile (gen m base))) = some a) ↔
    (∃ code : List Instr, pack (assemble code) = some a) :=
  ⟨fun ⟨m, h⟩ => ⟨compile (gen m base), h⟩, fun ⟨code, h⟩ => ⟨asm code, h⟩⟩

theorem released_iff_isa (c : ReleaseContract) :
    (∃ m : Sys Unit, pack (assemble (compile (gen m base))) = some a ∧ Released c a) ↔
    (∃ code : List Instr, pack (assemble code) = some a ∧ Released c a) := by
  rw [exists_and_right, exists_and_right, emits_iff_isa]

theorem inline_release (m : Sys α) (c : ReleaseContract) :
    (pack (assemble (compile (gen (asm (compile (gen m base))) base))) = some a ∧ Released c a) ↔
    (pack (assemble (compile (gen m base))) = some a ∧ Released c a) := Iff.rfl

example : compile (gen (Sys.add (arg 0) (arg 1)) 2) = asm! { add 2, 0, 1; } := rfl

/-- Given source termination, characterize every possible result of the inline block. -/
theorem inline_eval_iff (m : Sys α) {s t u : MSt} {k l : Cost Res}
    (h : Eval (gen m base) s t k) :
    Eval (gen (asm (compile (gen m base))) base) s u l ↔ u = t ∧ l = k := by
  change Eval (.asm (compile (gen m base))) s u l ↔ _
  constructor
  · intro runAsm
    cases runAsm with
    | asm steps => exact machine_eq_source h steps
  · rintro ⟨rfl, rfl⟩
    exact .asm (compile_run h)

end FormLang.Sys
