import FormLang.Machine.ObjectSpelling

namespace FormLang.Machine.ObjectPreamble
open Obj ObjectSpelling Isa Backend

private theorem pushOK {r : Nat} (h : r < 16) : Encoded (.push r) :=
  regular (i := .push r) (d := 0) h rfl

private theorem frame : Encoded (.offset 11 4 104) := by
  exact ⟨by decide, by decide, fun _ => rfl⟩

theorem header (m : Mode) (gp : UInt64) : Good (lead m gp) := by
  have z : Encoded (.zero 0) := regular (i := .zero 0) (d := 0) (by unfold X64.XOk; decide) rfl
  cases m <;> intro i hi <;> simp [lead, prologue, saved] at hi
  · rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      first | exact pushOK (by decide) | exact immediate (by decide) gp
  · rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      first | exact z | exact frame | exact pushOK (by decide) | exact immediate (by decide) gp

private theorem popOK {r : Nat} (h : r < 16) : Encoded (.pop r) :=
  regular (i := .pop r) (d := 0) h rfl

theorem trailer (m : Mode) : Good (match m with
    | .regs _ => saved.reverse.map Uop.pop
    | .spill => [.offset 4 11 112]) := by
  cases m with
  | regs =>
    intro i hi
    simp [saved] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;> exact popOK (by decide)
  | spill =>
    intro i hi
    obtain rfl := List.mem_singleton.mp hi
    exact ⟨by decide, by decide, fun _ => rfl⟩

theorem ret : Reads [0xc3] .ret := by
  exact ⟨by decide, by decide, fun _ => rfl⟩

end FormLang.Machine.ObjectPreamble
