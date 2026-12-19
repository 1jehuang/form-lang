import FormLang.Machine.ObjectPlan

namespace FormLang.Machine.ObjectSeen
open Obj ObjectMap ObjectPlan Isa

private theorem mark (xs : List Nat) (a : Array Bool) (i : Nat) (h : i < a.size) :
    let b := xs.foldl (fun v j => v.setIfInBounds j true) a
    i < b.size ∧ (b[i]?.getD false = true ↔ a[i]?.getD false = true ∨ i ∈ xs) := by
  induction xs generalizing a with
  | nil => simp [h]
  | cons j xs ih =>
    have step := ih (a.setIfInBounds j true) (by simpa using h)
    refine ⟨step.1, step.2.trans ?_⟩
    by_cases e : i = j
    · subst j; simp [Array.setIfInBounds, h]
    · simp [Array.setIfInBounds, e]; split <;> simp [Ne.symm e]

private theorem walk (C : List Instr) (a : Array Bool) (i : Nat) (h : i < a.size) :
    (C.foldl scan a)[i]?.getD false = true ↔ a[i]?.getD false = true ∨ Mentioned C i := by
  induction C generalizing a with
  | nil => simp [Mentioned]
  | cons r C ih =>
    have eq : scan a r = (reads r).foldl (fun v j => v.setIfInBounds j true) a := by
      cases r <;> rfl
    have step := mark (reads r) a i h
    rw [List.foldl_cons, eq, ih _ step.1, step.2]
    simp [Mentioned, or_assoc]

theorem visible {C : List Instr} {i : Nat} (hi : i < 27) :
    (seen C)[i]?.getD false = true ↔ Mentioned C i := by
  rw [seen, walk C _ i (by simpa using hi)]
  simp [hi]

theorem rows {m : Mode} {C : List Instr} (ok : ∀ i, Mentioned C i → m.has i = true)
    {row} (hr : row ∈ C) : usedBy m row = true := by
  have all : (reads row).all m.has = true := List.all_eq_true.mpr fun i hi => ok i ⟨row, hr, hi⟩
  cases row with
  | basic _ => exact all
  | bz _ _ => simpa [reads, usedBy] using all
  | jmp _ => rfl

end FormLang.Machine.ObjectSeen
