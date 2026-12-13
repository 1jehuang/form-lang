import FormLang.Experiments.MyersCorridor

/-! A different escape from full sweeps: bound the number of free diagonal
    steps by a common subsequence, rather than charging only for gaps. -/
namespace FormLang.MyersMatchBudget
open MyersUnary MyersCorridor

/-- Maximum number of match edges on any alignment, ignoring all costs. -/
def matchesMax : List UInt8 → List UInt8 → Nat
  | [], _ => 0
  | _::_, [] => 0
  | x::xs, y::ys => max (matchesMax xs (y::ys))
      (max (matchesMax (x::xs) ys) ((if x = y then 1 else 0) + matchesMax xs ys))
termination_by xs ys => xs.length + ys.length

private theorem options (x y : UInt8) (xs ys : List UInt8) :
    let total := matchesMax (x::xs) (y::ys)
    matchesMax xs (y::ys) ≤ total ∧ matchesMax (x::xs) ys ≤ total ∧
    (if x = y then 1 else 0) + matchesMax xs ys ≤ total := by
  intro total
  have h : matchesMax (x::xs) (y::ys) ≤ total := Nat.le_refl _
  rw [matchesMax, Nat.max_le, Nat.max_le] at h
  exact h

/-- Any optimal alignment pays at least the longer length minus free matches. -/
theorem budget (a b : List UInt8) :
    max a.length b.length ≤ distance a b + matchesMax a b := by
  induction a generalizing b with
  | nil => simp [distance, matchesMax]
  | cons x xs ih =>
    induction b with
    | nil => simp [distance, matchesMax]
    | cons y ys inner =>
      have v := ih (y::ys)
      have d := ih ys
      simp only [List.length_cons] at inner v ⊢
      rw [distance]
      obtain ⟨mv,mi,md⟩ := options x y xs ys
      rw [← Nat.add_min_add_right, ← Nat.add_min_add_right]
      apply Nat.le_min.mpr
      constructor
      · clear d md inner mi; omega
      apply Nat.le_min.mpr
      constructor
      · clear v mv d md; omega
      · clear v mv inner mi
        by_cases eq : x = y <;> simp only [eq, ↓reduceIte] at md ⊢ <;> omega

/-- The quantity distance + maximum matches - shorter length cannot increase
    along an optimal continuation. It dominates the absolute drift. -/
theorem preserve_match {keep : Mask} {r : Nat} (safe : Contains keep r)
    (a b : List UInt8)
    (h : distance a b + matchesMax a b ≤ min a.length b.length + r) :
    restricted keep a b = distance a b := by
  apply Nat.le_antisymm _ (lower _ _ _)
  induction a generalizing b with
  | nil => simp [restricted,distance]
  | cons x xs ih =>
    induction b with
    | nil => simp [restricted,distance]
    | cons y ys inner =>
      have bound := budget (x::xs) (y::ys)
      simp only [List.length_cons] at bound h
      have ok := safe xs.length ys.length (by omega) (by omega)
      rw [restricted, ok]
      simp only [ite_true]
      have opt := distance.eq_3 x xs y ys
      clear bound
      obtain ⟨mv,mi,md⟩ := options x y xs ys
      rcases Nat.le_total (1 + distance xs (y::ys))
          (min (1 + distance (x::xs) ys) ((if x = y then 0 else 1) + distance xs ys)) with del | other
      · rw [Nat.min_eq_left del] at opt
        rw [opt] at h ⊢
        clear del opt mi md
        exact Nat.le_trans (Nat.min_le_left _ _) (Nat.le_trans (Nat.min_le_left _ _)
          (Nat.add_le_add_left (ih _ (by simp only [List.length_cons]; omega)) _))
      rw [Nat.min_eq_right other] at opt
      rcases Nat.le_total (1 + distance (x::xs) ys) ((if x = y then 0 else 1) + distance xs ys) with ins | diag
      · rw [Nat.min_eq_left ins] at opt
        rw [opt] at h ⊢
        clear other ins opt mv md
        exact Nat.le_trans (Nat.min_le_left _ _) (Nat.le_trans (Nat.min_le_right _ _)
          (Nat.add_le_add_left (inner (by simp only [List.length_cons]; omega)) _))
      rw [Nat.min_eq_right diag] at opt
      rw [opt] at h ⊢
      clear other diag opt mv mi
      apply Nat.le_trans (Nat.min_le_right _ _)
      apply Nat.add_le_add_left
      apply ih
      by_cases eq : x = y <;> simp only [eq, ↓reduceIte] at h md <;> omega

/-- A candidate only has to exclude strictly better answers. Any upper
    bound on match count suffices, including one computed by a relaxation. -/
theorem certified {keep : Mask} {r : Nat} (safe : Contains keep r)
    (a b : List UInt8) (bound : Nat) (valid : matchesMax a b ≤ bound)
    (accept : restricted keep a b + bound ≤ min a.length b.length + r + 1) :
    restricted keep a b = distance a b := by
  have := lower keep a b
  by_cases h : restricted keep a b = distance a b
  · exact h
  exact preserve_match safe a b (by omega)

end FormLang.MyersMatchBudget
