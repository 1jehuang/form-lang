import Std

namespace FormLang.MatrixWidth

variable {α : Type} {w k : Nat}

/-- Count groups of original positions, not instructions or cycles. Flattening
preserves every position in order, even when byte values repeat. -/
def Groups (w : Nat) (xs : List α) (gs : List (List α)) : Prop :=
  gs.flatten = xs ∧ ∀ g ∈ gs, g.length ≤ w

theorem ceil_le (n : Nat) (hw : 0 < w) :
    (n + w - 1) / w ≤ k ↔ n ≤ k * w := by
  rw [← Nat.lt_succ_iff, Nat.div_lt_iff_lt_mul hw, Nat.succ_mul]
  omega

theorem lower {xs : List α} {gs : List (List α)} (hw : 0 < w) (h : Groups w xs gs) :
    (xs.length + w - 1) / w ≤ gs.length := by
  obtain ⟨rfl, cap⟩ := h
  rw [ceil_le _ hw]
  induction gs with
  | nil => simp
  | cons g gs ih =>
    simp only [List.flatten_cons, List.length_append, List.length_cons, Nat.succ_mul]
    have := cap g (by simp)
    have := ih (fun a ha => cap a (List.mem_cons_of_mem _ ha))
    omega

/-- Fill exactly k slots from the left. Excess slots, if any, are empty. -/
def fill (w : Nat) : Nat → List α → List (List α)
  | 0, _ => []
  | k + 1, xs => xs.take w :: fill w k (xs.drop w)

theorem fill_spec (xs : List α) (fits : xs.length ≤ k * w) :
    Groups w xs (fill w k xs) ∧ (fill w k xs).length = k := by
  induction k generalizing xs with
  | zero =>
    simp at fits
    simp [fits, Groups, fill]
  | succ k ih =>
    rw [Nat.succ_mul] at fits
    obtain ⟨⟨flat, cap⟩, count⟩ := ih (xs.drop w) (by rw [List.length_drop]; omega)
    simp [Groups, fill, flat, count]
    exact ⟨Nat.min_le_left _ _, cap⟩

theorem tight (xs : List α) (hw : 0 < w) :
    let k := (xs.length + w - 1) / w
    Groups w xs (fill w k xs) ∧ (fill w k xs).length = k :=
  fill_spec xs ((ceil_le _ hw).mp (Nat.le_refl _))

theorem width32 {xs : List α} (n : xs.length = 9687) {gs : List (List α)}
    (h : Groups 32 xs gs) : 303 ≤ gs.length := by
  have bound := lower (by decide) h
  rw [n] at bound
  exact bound

theorem width33 {xs : List α} (n : xs.length = 9687) :
    Groups 33 xs (fill 33 294 xs) ∧ (fill 33 294 xs).length = 294 := by
  have witness := tight xs (w := 33) (by decide)
  rw [n] at witness
  exact witness

end FormLang.MatrixWidth
