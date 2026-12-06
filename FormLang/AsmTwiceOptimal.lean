import FormLang.Asm

namespace FormLang.Asm
open Isa

/-- From entry to the end of the program, double register zero, preserving
memory and every other register. The implementation may use any cost. -/
def Doubles (code : List Instr) : Prop :=
  ∀ s : MSt, ∃ c, Steps code 0 s code.length
    { s with regs := upd s.regs 0 (s.regs 0 + s.regs 0) } c

/-- `twice` minimizes static Form ISA instruction count among all programs
satisfying `Doubles`, without restricting the competitor's opcodes. -/
theorem twice_shortest : Doubles twice ∧ twice.length = 1 ∧
    ∀ code, Doubles code → twice.length ≤ code.length := by
  refine ⟨fun s => ⟨_, twice_correct s⟩, rfl, ?_⟩
  intro code h
  cases code with
  | cons i tail => exact Nat.succ_le_succ (Nat.zero_le _)
  | nil =>
    let s : MSt := ⟨fun _ => 1, fun _ => 0⟩
    obtain ⟨c, run⟩ := h s
    have unchanged := (Steps.det (fetch_end []) run (Steps.refl (s := s))).1
    have impossible := congrArg (fun t : MSt => t.regs 0) unchanged
    change 2 = 1 at impossible
    contradiction

end FormLang.Asm
