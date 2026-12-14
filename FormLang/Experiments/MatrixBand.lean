import FormLang.Experiments.MyersSkew

namespace FormLang.MatrixBand
open MyersUnary

/-- Entire cells outside the static band become constant delete-all/insert-all
paths. Unlike a diagonal-edge mask this charges no gates there. -/
def cost (l r : Nat) : List UInt8 → List UInt8 → Nat
  | [], b => b.length
  | a@(_::_), [] => a.length
  | x::xs, y::ys =>
    if xs.length ≤ ys.length + l ∧ ys.length ≤ xs.length + r then
      min (1 + min (cost l r xs (y::ys)) (cost l r (x::xs) ys))
        ((if x = y then 0 else 1) + cost l r xs ys)
    else xs.length + ys.length + 2
termination_by a b => a.length + b.length

variable (l r : Nat)

theorem bounds (a b : List UInt8) :
    distance a b ≤ cost l r a b ∧ cost l r a b ≤ a.length + b.length := by
  induction a generalizing b with
  | nil => simp [distance, cost]
  | cons x xs ih =>
    induction b with
    | nil => simp [distance, cost]
    | cons y ys inner =>
      have h := ih (y::ys)
      have d := ih ys
      rw [distance, cost]
      simp only [List.length_cons] at h inner ⊢
      split <;> split <;> omega

/-- Budgets on directional drift are inherited along an optimal path. -/
theorem attained (a b : List UInt8)
    (ab : distance a b + a.length ≤ 2*l+1+b.length)
    (ba : distance a b + b.length ≤ 2*r+1+a.length) :
    cost l r a b ≤ distance a b := by
  induction a generalizing b with
  | nil => simp [cost, distance]
  | cons x xs ih =>
    induction b with
    | nil => simp [cost, distance]
    | cons y ys inner =>
      have u := length_lb (x::xs) (y::ys)
      have v := length_lb (y::ys) (x::xs)
      rw [symmetric (y::ys)] at v
      simp only [List.length_cons] at ab ba u v
      rw [cost, ite_eq_left (by constructor <;> omega)]
      have opt := distance.eq_3 x xs y ys
      by_cases h : distance (x::xs) (y::ys) = 1 + distance xs (y::ys)
      · clear opt u v
        have := ih (y::ys) (by simp only [List.length_cons]; omega)
          (by simp only [List.length_cons]; omega)
        rw [h]
        exact Nat.le_trans (Nat.min_le_left _ _) (Nat.add_le_add_left
          (Nat.le_trans (Nat.min_le_left _ _) this) _)
      by_cases k : distance (x::xs) (y::ys) = 1 + distance (x::xs) ys
      · clear opt u v h
        have := inner (by simp only [List.length_cons]; omega)
          (by simp only [List.length_cons]; omega)
        rw [k]
        exact Nat.le_trans (Nat.min_le_left _ _) (Nat.add_le_add_left
          (Nat.le_trans (Nat.min_le_right _ _) this) _)
      have diag : distance (x::xs) (y::ys) = (if x = y then 0 else 1) + distance xs ys := by omega
      clear opt u v h k
      rw [diag]
      exact Nat.le_trans (Nat.min_le_right _ _) (Nat.add_le_add_left (ih ys (by omega) (by omega)) _)

theorem exact (a b : List UInt8) (h : a.length ≤ b.length) :
    cost (a.length / 2) (b.length - (a.length+1)/2) a b = distance a b := by
  have := MyersSkew.upper a b h
  exact Nat.le_antisymm (attained _ _ a b (by omega) (by omega)) (bounds _ _ a b).1

end FormLang.MatrixBand
