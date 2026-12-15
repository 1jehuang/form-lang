import FormLang.Tail

/-! Exact population statistics on the supplied finite weights. No sampling or
independence assumption. Fractions are unreduced, compared by cross multiplication. -/
namespace FormLang.Statistics
variable {α : Type}

structure ExactRatio where
  num : Int
  den : Nat
  positive : 0 < den

def weight (d : Dist α) := d.mass (fun _ => true)

def weightedSum (d : Dist α) (f : α → Nat) : Nat :=
  d.foldr (fun x s => x.1 * f x.2 + s) 0

theorem weightedSum_add (d : Dist α) (f g : α → Nat) :
    weightedSum d (fun a => f a + g a) = weightedSum d f + weightedSum d g := by
  induction d with
  | nil => rfl
  | cons x d ih =>
    simp only [weightedSum, List.foldr, Nat.mul_add] at *
    rw [ih]
    omega

theorem weightedSum_const (d : Dist α) (c : Nat) :
    weightedSum d (fun _ => c) = weight d * c := by
  induction d with
  | nil => simp [weightedSum, weight, Dist.mass]
  | cons x d ih =>
    simp only [weightedSum, weight, Dist.mass, List.map, List.foldr, ite_true, Nat.add_mul] at *
    rw [ih]

def moment (d : Dist α) (f : α → Nat) (k : Nat) (h : 0 < weight d) : ExactRatio :=
  ⟨weightedSum d (fun a => f a ^ k), weight d, h⟩

def mean (d : Dist α) (f : α → Nat) (h : 0 < weight d) : ExactRatio :=
  ⟨weightedSum d f, weight d, h⟩

theorem moment_one (d : Dist α) (f : α → Nat) (h : 0 < weight d) :
    moment d f 1 h = mean d f h := by simp [moment, mean]

/-- Signed deviation multiplied by the total weight, avoiding rounded means. -/
def centered (d : Dist α) (f : α → Nat) (a : α) : Int :=
  ↑(weight d * f a) - ↑(weightedSum d f)

private def signedSum (d : Dist α) (f : α → Int) : Int :=
  d.foldr (fun x s => ↑x.1 * f x.2 + s) 0

/-- Two scaled deviations and one normalization give the denominator W³. -/
def covariance (d : Dist α) (f g : α → Nat) (h : 0 < weight d) : ExactRatio :=
  ⟨signedSum d (fun a => centered d f a * centered d g a), weight d ^ 3, Nat.pow_pos h⟩

def varianceNum (d : Dist α) (f : α → Nat) : Nat :=
  weightedSum d (fun a => (centered d f a).natAbs * (centered d f a).natAbs)

def variance (d : Dist α) (f : α → Nat) (h : 0 < weight d) : ExactRatio :=
  ⟨varianceNum d f, weight d ^ 3, Nat.pow_pos h⟩

theorem covariance_comm (d : Dist α) (f g : α → Nat) (h : 0 < weight d) :
    covariance d f g h = covariance d g f h := by
  unfold covariance
  rw [show (fun a => centered d f a * centered d g a) =
    (fun a => centered d g a * centered d f a) from funext fun _ => Int.mul_comm ..]

private theorem signed_square (d : Dist α) (u : α → Int) :
    signedSum d (fun a => u a * u a) =
      ↑(weightedSum d (fun a => (u a).natAbs * (u a).natAbs)) := by
  induction d with
  | nil => rfl
  | cons x d ih =>
    simp only [signedSum, weightedSum, List.foldr, Int.natCast_add, Int.natCast_mul,
      Int.natAbs_mul_self'] at *
    rw [ih]

theorem covariance_self (d : Dist α) (f : α → Nat) (h : 0 < weight d) :
    covariance d f f h = variance d f h := by
  unfold covariance variance varianceNum
  rw [signed_square]

/-- Charge a lower bound only on the selected event. -/
theorem mass_mul_le (d : Dist α) (E : α → Bool) (f : α → Nat) (t : Nat)
    (lower : ∀ a, E a → t ≤ f a) : d.mass E * t ≤ weightedSum d f := by
  induction d with
  | nil => simp [Dist.mass, weightedSum]
  | cons x d ih =>
    simp only [Dist.mass, List.map, List.foldr, Nat.add_mul, weightedSum] at *
    apply Nat.add_le_add _ ih
    split
    · exact Nat.mul_le_mul_left _ (lower _ ‹_›)
    · simp

/-- Unnormalized Markov bound, valid even for zero total mass or threshold. -/
theorem markov (d : Dist α) (f : α → Nat) (t : Nat) :
    d.mass (fun a => decide (t ≤ f a)) * t ≤ weightedSum d f :=
  mass_mul_le d _ f t (fun _ h => of_decide_eq_true h)

/-- For positive W, the event is |f - mean| ≥ t. Multiplying the probability
bound by W³ gives a pure mass inequality, also valid at W = 0. -/
theorem chebyshev (d : Dist α) (f : α → Nat) (t : Nat) :
    d.mass (fun a => decide (weight d * t ≤ (centered d f a).natAbs)) *
      (weight d * t) ^ 2 ≤ varianceNum d f := by
  unfold varianceNum
  apply mass_mul_le
  intro a ha
  have h : weight d * t ≤ (centered d f a).natAbs := of_decide_eq_true ha
  rw [Nat.pow_two]
  exact Nat.mul_le_mul h h

end FormLang.Statistics
