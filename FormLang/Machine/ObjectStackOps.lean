import FormLang.Machine.ObjectSpelling

namespace FormLang.Machine.ObjectStackOps
open Obj ObjectSpelling Isa Backend

private theorem signed {i : Nat} (hi : i < 27) :
    ObjectFetch.sign8 (disp i).toUInt8.toNat = disp i := by
  have table : ∀ j : Fin 27, ObjectFetch.sign8 (disp j.val).toUInt8.toNat = disp j.val := by decide
  exact table ⟨i, hi⟩

theorem get {d i : Nat} (hd : d ≤ 2) (hi : i < 27) : Encoded (getSlot d i) := by
  have h : d = 0 ∨ d = 1 ∨ d = 2 := by omega
  rcases h with rfl | rfl | rfl <;> refine ⟨by change 0 < 4; decide, by change 4 ≤ 10; decide, ?_⟩ <;> intro rest
  all_goals
    have s := signed hi
    simp only [getSlot, op, ite_true, List.map_cons, List.map_nil, List.cons_append, List.nil_append]
    generalize (disp i).toUInt8.toNat = b at s ⊢
    rw [← s]
    cases b <;> rfl

private theorem slot {i : Nat} (hi : i < 27) :
    Encoded (setSlot i) ∧ Encoded (.addMem 0 11 (disp i)) ∧
    Encoded (.subMem 0 11 (disp i)) ∧ Encoded (.cmpZero 11 (disp i)) := by
  unfold setSlot Encoded Reads
  simp [op]
  refine ⟨?_, ?_, ?_, ?_⟩
  all_goals
    intro rest
    have s := signed hi
    simp at s
    generalize (disp i).toNat % 256 = b at s ⊢
    rw [← s]
    cases b <;> rfl

private theorem cons {x xs} : Good (x :: xs) ↔ Encoded x ∧ Good xs := by
  simp [Good]

private theorem nil : Good [] := by simp [Good]

theorem rows {i : Instr} (ok : usedBy .spill i = true) : Good (ops .spill i) := by
  cases i with
  | jmp => exact nil
  | bz a _ => exact (cons.mpr ⟨(slot (i := a) (by simpa [usedBy, Mode.has] using ok)).2.2.2, nil⟩)
  | basic b =>
    cases b <;> simp [usedBy, operands, Mode.has] at ok
    all_goals simp only [ops, spillOps, cons, nil, and_true]
    case li => exact ⟨immediate (by decide) _, (slot ok).1⟩
    case add => exact ⟨get (by decide) ok.2.1, (slot ok.2.2).2.1, (slot ok.1).1⟩
    case' sub => refine ⟨get (by decide) ok.2.1, ?_, (slot ok.2.2).2.2.1, ?_, (slot ok.1).1⟩
    case' ld => refine ⟨get (by decide) ok.2, ?_, ?_, (slot ok.1).1⟩
    case' ldw k _ _ =>
      refine ⟨get (by decide) ok.2, ?_, ?_, (slot ok.1).1⟩
      rotate_left; cases k
    case' st => refine ⟨get (by decide) ok.1, ?_, get (by decide) ok.2, ?_⟩
    case' stw k _ _ =>
      refine ⟨get (by decide) ok.1, ?_, get (by decide) ok.2, ?_⟩
      rotate_left; cases k
    all_goals exact ⟨by decide, by decide, fun _ => rfl⟩

end FormLang.Machine.ObjectStackOps
