import FormLang.Statistics.Moments
import FormLang.Statistics.Finite

/-! Exact exponential tails. All powers, weights and cross products are natural
numbers. No sampling assumptions are implicit in a `Law`. -/
namespace FormLang.Statistics
variable {α : Type}

/-- Unnormalized exponential moment at integer base `b`. -/
def expMass (d : Dist α) (b : Nat) (f : α → Nat) :=
  weightedSum d (fun a => b ^ f a)

/-- Exponential Markov, including zero total mass. -/
theorem chernoff (d : Dist α) (f : α → Nat) (b t : Nat) (hb : 0 < b) :
    d.mass (fun a => decide (t ≤ f a)) * b ^ t ≤ expMass d b f := by
  unfold expMass
  apply mass_mul_le
  intro a ha
  exact Nat.pow_le_pow_right hb (of_decide_eq_true ha)

/-- Number of successes on a common finite sample space. -/
def hits : List (α → Bool) → α → Nat
  | [], _ => 0
  | x :: xs, a => (if x a then 1 else 0) + hits xs a

/-- Each next bit (read right to left) succeeds on at most half the mass
when reweighted by `b` per previous success. Independent bits of success
probability at most half suffice, but independence is not required. -/
def TiltedHalf (d : Dist α) (b : Nat) : List (α → Bool) → Prop
  | [] => True
  | x :: xs =>
    2 * weightedSum d (fun a => if x a then b ^ hits xs a else 0) ≤
      expMass d b (hits xs) ∧ TiltedHalf d b xs

private theorem splitExp (d : Dist α) (b : Nat) (hb : 0 < b)
    (x : α → Bool) (xs : List (α → Bool)) :
    expMass d b (hits (x :: xs)) = expMass d b (hits xs) +
      (b - 1) * weightedSum d (fun a => if x a then b ^ hits xs a else 0) := by
  induction d with
  | nil => simp [expMass, weightedSum]
  | cons p d ih =>
    simp only [expMass, weightedSum, List.foldr] at *
    rw [ih, Nat.mul_add (b - 1), Nat.add_add_add_comm (p.1 * b ^ hits xs p.2)]
    apply congrArg (· + _)
    rw [hits]
    cases x p.2 <;> simp [Nat.pow_add]
    rw [Nat.mul_left_comm (b - 1), ← Nat.mul_add, Nat.add_comm, ← Nat.succ_mul,
      show (b - 1).succ = b by omega]

/-- The one-step tilted inequalities telescope to the fair-bit MGF envelope. -/
theorem expMass_hits (d : Dist α) (b : Nat) (hb : 0 < b) (xs : List (α → Bool))
    (h : TiltedHalf d b xs) :
    2 ^ xs.length * expMass d b (hits xs) ≤ (b + 1) ^ xs.length * weight d := by
  induction xs with
  | nil => simp [expMass, show hits ([] : List (α → Bool)) = fun _ => 0 from rfl,
      weightedSum_const]
  | cons x xs ih =>
    rw [TiltedHalf] at h
    have step : 2 * expMass d b (hits (x :: xs)) ≤ (b + 1) * expMass d b (hits xs) := by
      rw [splitExp d b hb, Nat.mul_add, Nat.mul_left_comm 2 (b - 1),
        show b + 1 = 2 + (b - 1) by omega, Nat.add_mul]
      exact Nat.add_le_add_left (Nat.mul_le_mul_left _ h.1) _
    rw [List.length_cons, Nat.pow_succ, Nat.pow_succ, Nat.mul_assoc,
      Nat.mul_comm _ (b + 1), Nat.mul_assoc]
    refine Nat.le_trans (Nat.mul_le_mul_left _ step) ?_
    rw [Nat.mul_left_comm]
    exact Nat.mul_le_mul_left _ (ih h.2)

/-- One-sided Hoeffding-type bound for bit sums at threshold `t` (e.g.
`ceil(n/2) + k`). The probability is at most `((b+1)/2)^n / b^t`. -/
theorem hoeffdingBits (d : Law α) (b t : Nat) (hb : 0 < b) (xs : List (α → Bool))
    (h : TiltedHalf d.data b xs) :
    (2 ^ xs.length * b ^ t) * d.data.mass (fun a => decide (t ≤ hits xs a)) ≤
      (b + 1) ^ xs.length * d.total := by
  rw [Nat.mul_assoc, Nat.mul_comm (b ^ t)]
  exact Nat.le_trans (Nat.mul_le_mul_left _ (chernoff d.data (hits xs) b t hb))
    (expMass_hits d.data b hb xs h)

/-- At least 16 successes among 20: the base-four bound is below 1/40. -/
theorem sixteenOfTwenty (d : Law α) (xs : List (α → Bool)) (hn : xs.length = 20)
    (h : TiltedHalf d.data 4 xs) :
    d.AtMost (fun a => decide (16 ≤ hits xs a)) ⟨1,40,by decide,by decide⟩ := by
  have H := hoeffdingBits d 4 16 (by decide) xs h
  rw [hn] at H
  unfold Law.AtMost
  simp only [Nat.one_mul]
  apply Nat.le_of_mul_le_mul_left _ (show 0 < (4 + 1) ^ 20 by decide)
  rw [← Nat.mul_assoc]
  exact Nat.le_trans (Nat.mul_le_mul_right _ (by decide)) H

private def coins : Law (Bool × Bool) :=
  ⟨[(1,false,false),(1,false,true),(1,true,false),(1,true,true)], by decide⟩

-- Two independent fair bits, and a dependent pair with opposite outcomes.
example : 36 * coins.data.mass (fun a => decide (2 ≤ hits [Prod.fst, Prod.snd] a)) ≤
    16 * coins.total := by
  apply hoeffdingBits coins 3 2 (by decide) [Prod.fst, Prod.snd]
  simp only [TiltedHalf]
  decide

example : TiltedHalf coins.data 4 [Prod.fst, fun a => !a.1] := by
  simp only [TiltedHalf]
  decide

end FormLang.Statistics
