import FormLang.Statistics.Finite

/-! One-shot guessing with a specified observation. The channel takes a secret
and a fresh independent seed. Only the seed and prior need finite support. -/
namespace FormLang.Statistics
variable {S R A B : Type} [DecidableEq S]

/-- Every fixed guess succeeds with probability at most 2⁻ᵏ. Repeated
occurrences of the same secret contribute to a single event. -/
def Law.MinEntropyAtLeast (prior : Law S) (k : Nat) : Prop :=
  ∀ s, 2 ^ k * prior.data.mass (fun x => decide (x = s)) ≤ prior.total

/-- Success numerator with denominator prior.total * seed.total. -/
def guessMass (prior : Law S) (seed : Law R) (run : S → R → A)
    (observe : A → B) (guess : B → S) : Nat :=
  prior.data.foldr (fun x acc => x.1 * seed.data.mass
    (fun r => decide (x.2 = guess (observe (run x.2 r)))) + acc) 0

/-- Every decoding strategy is within a factor 2ᵇ of some blind guess.
This compares optimal one-shot success, not Shannon information. -/
def GuessLeakageAtMost (prior : Law S) (seed : Law R) (run : S → R → A)
    (observe : A → B) (b : Nat) : Prop :=
  ∀ guess, ∃ s, guessMass prior seed run observe guess ≤
    2 ^ b * prior.data.mass (fun x => decide (x = s)) * seed.total

/-- Worst case over all finitely supported priors for this channel. -/
def GuessCapacityAtMost (seed : Law R) (run : S → R → A)
    (observe : A → B) (b : Nat) : Prop :=
  ∀ prior, GuessLeakageAtMost prior seed run observe b

variable {prior : Law S} {seed : Law R} {run : S → R → A} {observe : A → B}

theorem GuessLeakageAtMost.residual {k b : Nat}
    (h : GuessLeakageAtMost prior seed run observe b)
    (entropy : prior.MinEntropyAtLeast (k + b)) (guess : B → S) :
    2 ^ k * guessMass prior seed run observe guess ≤ prior.total * seed.total := by
  obtain ⟨s, hs⟩ := h guess
  apply Nat.le_trans (Nat.mul_le_mul_left _ hs)
  rw [← Nat.mul_assoc, ← Nat.mul_assoc, ← Nat.pow_add]
  exact Nat.mul_le_mul_right _ (entropy s)

theorem GuessCapacityAtMost.postprocess {b : Nat} {C : Type}
    (h : GuessCapacityAtMost seed run observe b) (f : B → C) :
    GuessCapacityAtMost seed run (f ∘ observe) b :=
  fun p g => h p (g ∘ f)

/-- Equal distributions as seen by all Boolean tests of the observation.
The two experiments have identical denominators because they use the same seed law. -/
def ObservationEquiv (seed : Law R) (left right : R → A) (observe : A → B) : Prop :=
  ∀ e : B → Bool, seed.data.mass (e ∘ observe ∘ left) =
    seed.data.mass (e ∘ observe ∘ right)

/-- Compare secrets in the same public input class. -/
def DistributionalNoninterference (seed : Law R) (run : S → R → A)
    (observe : A → B) (lowEq : S → S → Prop) : Prop :=
  ∀ x y, lowEq x y → ObservationEquiv seed (run x) (run y) observe

variable {lowEq : S → S → Prop}

omit [DecidableEq S] in
theorem DistributionalNoninterference.event
    (h : DistributionalNoninterference seed run observe lowEq) {x y : S}
    (same : lowEq x y) (e : B → Bool) (r : Risk) :
    (seed.map (observe ∘ run x)).AtMost e r ↔ (seed.map (observe ∘ run y)).AtMost e r := by
  rw [Law.map_iff, Law.map_iff]
  unfold Law.AtMost
  rw [h x y same e]

omit [DecidableEq S] in
theorem DistributionalNoninterference.postprocess {C : Type}
    (h : DistributionalNoninterference seed run observe lowEq) (f : B → C) :
    DistributionalNoninterference seed run (f ∘ observe) lowEq :=
  fun x y same e => h x y same (e ∘ f)

private def fairBit : Law Bool := ⟨[(1,false),(1,true)], by decide⟩

/-- A fresh fair mask gives isolation for every test even though changing the
secret at a fixed seed changes the observation. -/
theorem masked_bit : DistributionalNoninterference fairBit Bool.xor id (fun _ _ => True) := by
  intro x y _ e
  cases x <;> cases y <;> simp [fairBit, Dist.mass, Nat.add_comm]

/-- One bit of prior min-entropy does not survive revealing the bit. -/
theorem reveal_bit : fairBit.MinEntropyAtLeast 1 ∧
    ¬ GuessLeakageAtMost fairBit fairBit (fun s _ => s) id 0 := by
  constructor
  · intro s; cases s <;> decide
  · intro h
    obtain ⟨s, hs⟩ := h id
    cases s <;> exact (by decide : ¬ (4 : Nat) ≤ 2) hs

end FormLang.Statistics
