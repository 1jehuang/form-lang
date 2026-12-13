import Std

namespace FormLang.MyersUnary

/-- Unit-cost Levenshtein recurrence on byte lists. -/
def distance : List UInt8 → List UInt8 → Nat
  | [], ys => ys.length
  | x :: xs, [] => xs.length + 1
  | x :: xs, y :: ys =>
    min (1 + distance xs (y :: ys))
      (min (1 + distance (x :: xs) ys) ((if x = y then 0 else 1) + distance xs ys))
termination_by xs ys => xs.length + ys.length

private theorem lower (n m k b : Nat) (hb : b ≤ 1) :
    max (n+1) (m+1) - min (n+1) (k+b) ≤
    min (1 + (max n (m+1) - min n (k+b)))
      (min (1 + (max (n+1) m - min (n+1) k))
        ((1-b) + (max n m - min n k))) := by
  rw [Nat.le_min, Nat.le_min]
  exact ⟨by omega, by omega, by omega⟩

private theorem step (n m k : Nat) (bound : k ≤ m) (b : Nat) (hb : b ≤ 1) :
    min (1 + (max n (m+1) - min n (k+b)))
      (min (1 + (max (n+1) m - min (n+1) k))
        ((1-b) + (max n m - min n k))) =
    max (n+1) (m+1) - min (n+1) (k+b) := by
  apply Nat.le_antisymm
  · -- A matching byte can be consumed. On a mismatch, insert if
    -- the longer target has enough later matches, otherwise substitute.
    apply Nat.le_trans (Nat.min_le_right _ _)
    by_cases h : n < k ∧ b = 0
    · apply Nat.le_trans (Nat.min_le_left _ _); omega
    · apply Nat.le_trans (Nat.min_le_right _ _); omega
  · exact lower n m k b hb

theorem unary (a : UInt8) (n : Nat) (ys : List UInt8) :
    distance (List.replicate n a) ys = max n ys.length - min n (ys.count a) := by
  induction n generalizing ys with
  | zero => simp [distance]
  | succ n ih =>
    rw [List.replicate_succ]
    induction ys with
    | nil => simp [distance]
    | cons y ys tail =>
      rw [distance, ih, tail, ih, List.length_cons, List.count_cons]
      by_cases h : a = y
      · subst y
        simpa using step n ys.length (ys.count a) (List.count_le_length) 1 (by decide)
      · simpa [h, Ne.symm h] using step n ys.length (ys.count a) (List.count_le_length) 0 (by decide)

theorem symmetric (xs ys : List UInt8) : distance xs ys = distance ys xs := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp [distance]
  | cons x xs outer =>
    induction ys with
    | nil => simp [distance]
    | cons y ys inner =>
      conv => lhs; rw [distance]
      conv => rhs; rw [distance]
      rw [outer (y :: ys), inner, outer ys]
      simp only [eq_comm (a := x) (b := y)]
      omega

theorem length_lb (xs ys : List UInt8) : ys.length ≤ xs.length + distance xs ys := by
  induction xs generalizing ys with
  | nil => simp [distance]
  | cons x xs outer =>
    induction ys with
    | nil => simp
    | cons y ys inner =>
      have h := outer (y :: ys)
      have h' := outer ys
      simp only [List.length_cons] at h inner ⊢
      rw [distance]
      omega

/-- A subsequence can be aligned using insertions alone. -/
theorem subsequence {xs ys : List UInt8} (h : xs.Sublist ys) :
    distance xs ys = ys.length - xs.length := by
  have low := length_lb xs ys
  suffices distance xs ys + xs.length ≤ ys.length by omega
  clear low
  induction h with
  | slnil => simp [distance]
  | @cons xs ys a _ ih =>
    cases xs with
    | nil => simp [distance]
    | cons x xs =>
      rw [distance]
      simp only [List.length_cons] at ih ⊢
      omega
  | @cons_cons xs ys a _ ih =>
    simp only [List.length_cons, distance, ite_true]
    omega

end FormLang.MyersUnary
