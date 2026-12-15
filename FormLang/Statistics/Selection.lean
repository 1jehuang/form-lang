import FormLang.Statistics.Finite
import FormLang.OnlineOpt

/-! Exact finite decision problems. All coordinates are losses, so smaller is
better. The candidate and ambiguity sets are supplied explicitly, not inferred. -/
namespace FormLang.Statistics

variable {α C : Type}

/-- Unbounded nonnegative loss, kept as a fraction even for competing laws
with different total weights. -/
structure Loss where
  num : Nat
  den : Nat
  positive : 0 < den

instance : LE Loss := ⟨fun a b => a.num * b.den ≤ b.num * a.den⟩
instance (a b : Loss) : Decidable (a ≤ b) :=
  inferInstanceAs (Decidable (a.num * b.den ≤ b.num * a.den))

theorem Loss.total (a b : Loss) : a ≤ b ∨ b ≤ a := Nat.le_total _ _

theorem Loss.trans {a b c : Loss} (ab : a ≤ b) (bc : b ≤ c) : a ≤ c := by
  change a.num * b.den ≤ b.num * a.den at ab
  change b.num * c.den ≤ c.num * b.den at bc
  apply Nat.le_of_mul_le_mul_right _ b.positive
  exact calc
    a.num * c.den * b.den = a.num * b.den * c.den := by ac_rfl
    _ ≤ b.num * a.den * c.den := Nat.mul_le_mul_right _ ab
    _ = b.num * c.den * a.den := by ac_rfl
    _ ≤ c.num * b.den * a.den := Nat.mul_le_mul_right _ bc
    _ = c.num * a.den * b.den := by ac_rfl

def expectedLoss (O : OnlineProblem) (d : Law O.Trace) (p : O.Pol) : Loss :=
  ⟨O.expCost d.data p, d.total, d.positive⟩

theorem expectedLoss_le (O : OnlineProblem) (d : Law O.Trace) (p q : O.Pol) :
    expectedLoss O d p ≤ expectedLoss O d q ↔ O.expCost d.data p ≤ O.expCost d.data q :=
  Nat.mul_le_mul_right_iff d.positive

def tailLoss (cost : C → α → Nat) (limit : Nat) (d : Law α) (p : C) : Loss :=
  let r := d.probability (fun x => decide (limit < cost p x))
  ⟨r.num, r.den, r.positive⟩

theorem tailLoss_le (cost : C → α → Nat) (limit : Nat) (d : Law α) (p : C) (r : Risk) :
    tailLoss cost limit d p ≤ ⟨r.num, r.den, r.positive⟩ ↔ d.Tail (cost p) limit r := by
  unfold Law.Tail Law.AtMost
  rw [Nat.mul_comm r.den]
  rfl

/-- Nonempty finite search domain. -/
structure Choices (C : Type) where
  first : C
  rest : List C

namespace Choices

instance : Membership C (Choices C) := ⟨fun s x => x ∈ s.first :: s.rest⟩

/-- Replace the incumbent only on strict improvement. Transitivity alone
suffices to preserve nondominance, even for incomparable alternatives. -/
private def scan (R : C → C → Prop) [DecidableRel R]
    (tr : ∀ {x y z}, R x y → R y z → R x z) (a : C) (xs : List C) :
    {p : C // p ∈ a :: xs ∧ ∀ q ∈ a :: xs, R q p → R p q} := by
  match xs with
  | [] => exact ⟨a, by simp⟩
  | b :: xs =>
    obtain ⟨p, hp, opt⟩ := scan R tr a xs
    by_cases h : R b p ∧ ¬R p b
    · refine ⟨b, by simp, ?_⟩
      intro q hq hqb
      simp only [List.mem_cons] at hq
      rcases hq with hq | rfl | hq
      · exact False.elim (h.2 (tr (opt q (by simp [hq]) (tr hqb h.1)) hqb))
      · exact hqb
      · exact False.elim (h.2 (tr (opt q (List.mem_cons_of_mem _ hq) (tr hqb h.1)) hqb))
    · refine ⟨p, ?_, ?_⟩
      · simp only [List.mem_cons] at hp ⊢
        exact hp.imp_right Or.inr
      intro q hq hqp
      simp only [List.mem_cons] at hq
      rcases hq with hq | rfl | hq
      · exact opt q (by simp [hq]) hqp
      · exact Decidable.byContradiction fun hn => h ⟨hqp, hn⟩
      · exact opt q (List.mem_cons_of_mem _ hq) hqp

private def best (s : Choices C) (R : C → C → Prop) [DecidableRel R]
    (tr : ∀ {x y z}, R x y → R y z → R x z) (total : ∀ x y, R x y ∨ R y x) :
    {p : C // p ∈ s ∧ ∀ q ∈ s, R p q} := by
  obtain ⟨p, hp, opt⟩ := scan R tr s.first s.rest
  exact ⟨p, hp, fun q hq => (total p q).elim id (opt q hq)⟩

def minimize (s : Choices C) (f : C → Loss) :
    {p : C // p ∈ s ∧ ∀ q ∈ s, f p ≤ f q} :=
  best s (fun p q => f p ≤ f q) Loss.trans (fun _ _ => Loss.total _ _)

def worstLaw (laws : Choices (Law α)) (f : Law α → C → Loss) (p : C) :
    {d : Law α // d ∈ laws ∧ ∀ e ∈ laws, f e p ≤ f d p} :=
  best laws (fun d e => f e p ≤ f d p) (fun h k => Loss.trans k h)
    (fun _ _ => Loss.total _ _)

def worstLoss (laws : Choices (Law α)) (f : Law α → C → Loss) (p : C) :=
  f (laws.worstLaw f p).val p

def robust (s : Choices C) (laws : Choices (Law α)) (f : Law α → C → Loss) :=
  s.minimize (laws.worstLoss f)

/-- Every admitted law meets any uniform bound achievable by a competitor. -/
theorem robust_bound (s : Choices C) (laws : Choices (Law α)) (f : Law α → C → Loss)
    {q : C} (hq : q ∈ s) {b : Loss} (bound : ∀ d ∈ laws, f d q ≤ b)
    {e : Law α} (he : e ∈ laws) : f e (s.robust laws f).val ≤ b := by
  exact Loss.trans ((laws.worstLaw f _).property.2 e he)
    (Loss.trans ((s.robust laws f).property.2 q hq)
      (bound _ (laws.worstLaw f q).property.1))

end Choices

def selectExpected (O : OnlineProblem) (s : Choices O.Pol) (d : Law O.Trace) :=
  s.minimize (expectedLoss O d)

theorem selectExpected_optimal (O : OnlineProblem) (s : Choices O.Pol) (d : Law O.Trace)
    (covers : ∀ q, q ∈ s) : O.OptimalUnder d.data (selectExpected O s d).val :=
  fun q => (expectedLoss_le O d _ q).mp ((selectExpected O s d).property.2 q (covers q))

def selectTail (s : Choices C) (cost : C → α → Nat) (limit : Nat) (d : Law α) :=
  s.minimize (tailLoss cost limit d)

theorem selectTail_feasible (s : Choices C) (cost : C → α → Nat) (limit : Nat) (d : Law α)
    {q : C} (hq : q ∈ s) {r : Risk} (h : d.Tail (cost q) limit r) :
    d.Tail (cost (selectTail s cost limit d).val) limit r :=
  (tailLoss_le cost limit d _ r).mp (Loss.trans ((selectTail s cost limit d).property.2 q hq)
    ((tailLoss_le cost limit d q r).mpr h))

/-- Performance cost, failure risk, energy cost and uncertainty penalty.
No conversion rates or ordering of priorities are assumed. -/
structure Objectives where
  performance : Loss
  failure : Loss
  energy : Loss
  uncertainty : Loss

def Objectives.noWorse (a b : Objectives) :=
  a.performance ≤ b.performance ∧ a.failure ≤ b.failure ∧
  a.energy ≤ b.energy ∧ a.uncertainty ≤ b.uncertainty

instance : DecidableRel Objectives.noWorse := by
  intro a b
  unfold Objectives.noWorse
  infer_instance

theorem Objectives.trans {a b c : Objectives} (h : a.noWorse b) (k : b.noWorse c) :
    a.noWorse c :=
  ⟨Loss.trans h.1 k.1, Loss.trans h.2.1 k.2.1, Loss.trans h.2.2.1 k.2.2.1,
    Loss.trans h.2.2.2 k.2.2.2⟩

/-- Return one nondominated alternative: any weak improvement must tie on
all four normalized coordinates. -/
def Choices.pareto (s : Choices C) (f : C → Objectives) :
    {p : C // p ∈ s ∧ ∀ q ∈ s, (f q).noWorse (f p) → (f p).noWorse (f q)} :=
  Choices.scan (fun p q => (f p).noWorse (f q)) Objectives.trans s.first s.rest

end FormLang.Statistics
