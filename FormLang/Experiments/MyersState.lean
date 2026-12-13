import FormLang.Experiments.MyersUnary

namespace FormLang.MyersState

open MyersUnary

theorem distance_eq_zero_iff (xs ys : List UInt8) : distance xs ys = 0 ↔ xs = ys := by
  induction xs generalizing ys with
  | nil => simp [distance]
  | cons x xs ih =>
    cases ys with
    | nil => simp [distance]
    | cons y ys =>
      rw [distance, List.cons.injEq, ← ih ys]
      by_cases h : x = y <;> simp [h] <;> omega

/-- `save` is the complete state after reading the first input. Even if `finish`
can inspect the entire second input at once and only length-`n` pairs need
exact answers, `save` must distinguish all 256^n possible first inputs. -/
theorem save_injective {State : Type} (n : Nat)
    (save : List UInt8 → State) (finish : State → List UInt8 → Nat)
    (correct : ∀ xs ys : List UInt8, xs.length = n → ys.length = n →
      finish (save xs) ys = distance xs ys)
    {xs ys : List UInt8} (hx : xs.length = n) (hy : ys.length = n)
    (same : save xs = save ys) : xs = ys := by
  apply (distance_eq_zero_iff xs ys).mp
  rw [← correct xs ys hx hy, same, correct ys ys hy hy]
  exact (distance_eq_zero_iff ys ys).mpr rfl

end FormLang.MyersState
