import FormLang.Machine.ObjectSpelling

namespace FormLang.Machine.ObjectRegOps
open Obj ObjectSpelling Isa Backend

private theorem bounds {h : Homes} {i : Nat} (ok : used h i = true) :
    h i < 16 ∧ h i ≠ 4 := by
  simp [used] at ok
  omega

private theorem narrow (k : SW) : k.bytes = 1 ∨ k.bytes = 2 ∨ k.bytes = 4 := by
  cases k <;> decide

private theorem load (k : SW) {d : Nat} (hd : d < 16) :
    Encoded (.load k.bytes d 14 0) := by
  have ne : k.bytes ≠ 8 := by have := narrow k; omega
  simp [Encoded, op, ne]
  exact regular (i := .ldz k.bytes d 14) (d := 0) ⟨narrow k, hd, by decide⟩ rfl

private theorem store (k : SW) {d : Nat} (hd : d < 16) :
    Encoded (.store k.bytes 14 0 d) := by
  have ne : k.bytes ≠ 8 := by have := narrow k; omega
  simp [Encoded, op, ne]
  exact regular (i := .stn k.bytes 14 d) (d := 0) ⟨narrow k, by decide, hd⟩ rfl

private theorem address {a : Nat} (ha : a < 16 ∧ a ≠ 4) :
    Encoded (.lea 14 15 a 8) ∧ Encoded (.lea 14 15 a 1) :=
  ⟨regular (i := .leaS 14 15 a) (d := 0) ⟨by decide, by decide, ha⟩ rfl,
   regular (i := .lea 14 15 a) (d := 0) ⟨by decide, by decide, ha⟩ rfl⟩

theorem rows {h : Homes} {i : Instr} (ok : usedBy (.regs h) i = true) :
    Good (ops (.regs h) i) := by
  cases i with
  | jmp => simp [Good, ops]
  | bz r _ =>
    simp [Good, ops]
    exact regular (i := .test (h r)) (d := 0) (bounds (h := h) (i := r) ok).1 rfl
  | basic b =>
    cases b <;> simp [usedBy, operands, Mode.has, Good, ops, regOps] at ok ⊢
    case li => exact immediate (bounds ok).1 _
    case add d a b =>
      exact regular (i := .lea (h d) (h a) (h b)) (d := 0)
        ⟨(bounds ok.1).1, (bounds ok.2.1).1, bounds ok.2.2⟩ rfl
    case sub d a b =>
      exact ⟨regular (i := .movR 14 (h a)) (d := 0) ⟨by decide, (bounds ok.2.1).1⟩ rfl,
        regular (i := .zero 13) (d := 0) (by simp [X64.XOk]) rfl,
        regular (i := .subR 14 (h b)) (d := 0) ⟨by decide, (bounds ok.2.2).1⟩ rfl,
        regular (i := .cmovb 14 13) (d := 0) (by simp [X64.XOk]) rfl,
        regular (i := .movR (h d) 14) (d := 0) ⟨(bounds ok.1).1, by decide⟩ rfl⟩
    case ld d a =>
      exact ⟨(address (bounds ok.2)).1,
        regular (i := .ld (h d) 14) (d := 0) ⟨(bounds ok.1).1, by decide⟩ rfl⟩
    case st a v =>
      exact ⟨(address (bounds ok.1)).1,
        regular (i := .st 14 (h v)) (d := 0) ⟨by decide, (bounds ok.2).1⟩ rfl⟩
    case ldw k _ _ => exact ⟨(address (bounds ok.2)).2, load k (bounds ok.1).1⟩
    case stw k _ _ => exact ⟨(address (bounds ok.1)).2, store k (bounds ok.2).1⟩
    case fence => exact regular (i := .mfence) (d := 0) trivial rfl

end FormLang.Machine.ObjectRegOps
