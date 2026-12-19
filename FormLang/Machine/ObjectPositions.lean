import FormLang.Machine.ObjectAudit

namespace FormLang.Machine.ObjectPositions
open Obj Isa

private theorem prefixAdvance {file p xs q} (h : scan file p xs = some q) (k : Nat) :
    advanceBytes file (xs.length + k) p = advanceBytes file k q := by
  induction xs generalizing p with
  | nil => simp [scan] at h; simp [h]
  | cons i is ih =>
    rw [scan] at h
    split at h <;> try contradiction
    rename_i j a e
    split at h <;> try contradiction
    rw [List.length_cons, Nat.succ_add, advanceBytes, e]
    exact ih h

private theorem tailAdvance {file l n pc b c d} (h : tailOK file l n pc b c d = true) :
    advanceBytes file 1 b = some (l (pc+1)) := by
  simp only [tailOK, Bool.and_eq_true] at h
  obtain ⟨_, h⟩ := h
  split at h <;> try contradiction
  all_goals
    rename_i off q e
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    simp [advanceBytes, e, h.1.2]

private theorem rowAdvance {file m l n pc i} (h : rowOK file m l n pc i = true) :
    advanceBytes file (Obj.cost m i) (l pc) = some (l (pc+1)) := by
  simp only [rowOK, Bool.and_eq_true] at h
  obtain ⟨_, h⟩ := h
  split at h <;> try contradiction
  rename_i b e
  rw [Obj.cost, prefixAdvance e]
  cases i with
  | basic _ => simpa [hasTail, advanceBytes] using congrArg some (show b = l (pc+1) by simpa using h)
  | jmp d => exact tailAdvance (c := false) (d := d) (n := n) h
  | bz _ d => exact tailAdvance (c := true) (d := d) (n := n) h

private theorem walk {file m l n pc C} (v : rowsOK file m l n pc C = true)
    (a : Array Nat) (sz : a.size = pc+1) (ok : ∀ j, j ≤ pc → a[j]? = some (l j)) :
    ∃ b, walkTable file m C (l pc) a = some b ∧ b.size = pc+C.length+1 ∧
      ∀ j, j ≤ pc+C.length → b[j]? = some (l j) := by
  induction C generalizing pc a with
  | nil => exact ⟨a, rfl, sz, ok⟩
  | cons i is ih =>
    rw [rowsOK, Bool.and_eq_true] at v
    rw [walkTable, rowAdvance v.1, List.length_cons, ← Nat.add_assoc, Nat.add_right_comm pc is.length 1]
    apply ih v.2 (a.push (l (pc+1))) (by simp [sz])
    intro j hj
    by_cases h : j = pc+1
    · subst j; rw [Array.getElem?_push]; simp [sz]
    · simpa [Array.getElem?_push, sz, h, show j < pc+1 by omega] using ok j (by omega)

theorem realize {file : Bytes} {C : List Instr} {m : Mode} {header : List Uop} {l : Locations}
    (start : scan file 0 header = some (l 0)) (v : rowsOK file m l C.length 0 C = true)
    (outside : ∀ j, C.length < j → l j = file.size) : positionsWith file C m header = some l := by
  obtain ⟨b, e, sz, ok⟩ := walk v #[l 0] rfl (by intro j hj; obtain rfl : j = 0 := (by omega); rfl)
  simp only [Nat.zero_add] at sz ok
  simp [positionsWith, start, e]
  funext j
  by_cases h : j ≤ C.length
  · simp [ok j h]
  · simp [Array.getElem?_eq_none (show b.size ≤ j by omega), outside j (by omega)]

end FormLang.Machine.ObjectPositions
