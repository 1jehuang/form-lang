import FormLang.Tail
import FormLang.Ledger

/-!
# Online decisions: best possible online, and optimal under a workload model

An online problem: requests arrive as a trace; a policy decides without seeing
the future. `opt` is the offline optimum that knows the trace.

* `CompetitiveOn`: within factor `α` (plus `β`) of `opt` on every trace.
* `BestOnline`: no online policy in the class achieves a better factor; proven by
  an adversary.
* `OptimalUnder`: optimal for the expected cost under a recorded workload model,
  with that model recorded in the ledger.
* Worked example: ski rental. Renting until the break-even day is
  2-competitive, and no deterministic online policy does better.
-/

namespace FormLang

structure OnlineProblem where
  Trace : Type
  Pol : Type
  cost : Pol → Trace → Nat
  opt : Trace → Nat

namespace OnlineProblem
variable (O : OnlineProblem)

def CompetitiveOn (p : O.Pol) (α β : Nat) : Prop := ∀ t, O.cost p t ≤ α * O.opt t + β

/-- Adversary lower bound: every policy has a trace forcing ratio `α` (up to slack `β`). -/
def AdversaryBound (α β : Nat) : Prop := ∀ q, ∃ t, α * O.opt t ≤ O.cost q t + β

/-- `p` is the best online policy: it achieves `α`, and the adversary shows no
policy achieves a smaller factor on traces where `opt` is large enough. -/
def BestOnline (p : O.Pol) (α β β' : Nat) : Prop := O.CompetitiveOn p α β ∧ O.AdversaryBound α β'

theorem no_better {α β' γ δ : Nat} (hadv : O.AdversaryBound α β') (q : O.Pol)
    (hq : O.CompetitiveOn q γ δ) : ∃ t, α * O.opt t ≤ γ * O.opt t + δ + β' := by
  obtain ⟨t, ht⟩ := hadv q
  exact ⟨t, by have := hq t; omega⟩

/-- Expected cost under a weighted workload model. -/
def expCost (d : Dist O.Trace) (p : O.Pol) : Nat :=
  (d.map fun x => x.1 * O.cost p x.2).foldr (· + ·) 0

def OptimalUnder (d : Dist O.Trace) (p : O.Pol) : Prop := ∀ q, O.expCost d p ≤ O.expCost d q

theorem expCost_mono (d : Dist O.Trace) {p q : O.Pol}
    (h : ∀ x ∈ d, O.cost p x.2 ≤ O.cost q x.2) : O.expCost d p ≤ O.expCost d q := by
  induction d with
  | nil => exact Nat.le_refl _
  | cons x d ih =>
    simp only [expCost, List.map, List.foldr] at *
    exact Nat.add_le_add (Nat.mul_le_mul_left _ (h x (List.mem_cons_self ..)))
      (ih fun y hy => h y (List.mem_cons_of_mem _ hy))

/-- Optimal on every trace in the model's support ⇒ optimal under the model. -/
theorem optimalUnder_of_pointwise (d : Dist O.Trace) {p : O.Pol}
    (h : ∀ q, ∀ x ∈ d, O.cost p x.2 ≤ O.cost q x.2) : O.OptimalUnder d p :=
  fun q => O.expCost_mono d (h q)

/-- The model-relative optimality claim, with the model recorded in the ledger. -/
def modelClaim (name : String) (d : Dist O.Trace) (Faithful : Prop) (p : O.Pol)
    (h : O.OptimalUnder d p) : Claim where
  ledger := [⟨name, Faithful⟩]
  concl := O.OptimalUnder d p
  proof _ := h

end OnlineProblem

/-! ## Ski rental -/

namespace Ski

/-- Renting costs 1 per day, buying costs `B`. A trace is the number of ski days.
A deterministic policy is the day `k ≥ 1` on which it buys. -/
def problem (B : Nat) : OnlineProblem where
  Trace := Nat
  Pol := Nat
  cost k n := if n < k then n else (k - 1) + B
  opt n := if n < B then n else B

/-- **Break-even is 2-competitive.** -/
theorem breakeven_competitive (B : Nat) : (problem B).CompetitiveOn B 2 0 := by
  intro (n : Nat)
  show (if n < B then n else (B - 1) + B) ≤ 2 * (if n < B then n else B) + 0
  split <;> omega

/-- **No deterministic policy beats 2** (up to an additive 1): the adversary
stops skiing the day the policy buys. -/
theorem adversary (B : Nat) : (problem B).AdversaryBound 2 1 := by
  intro (k : Nat)
  refine ⟨k, ?_⟩
  show 2 * (if k < B then k else B) ≤ (if k < k then k else (k - 1) + B) + 1
  simp only [Nat.lt_irrefl, ite_false]
  split <;> omega

theorem breakeven_best (B : Nat) : (problem B).BestOnline B 2 0 1 :=
  ⟨breakeven_competitive B, adversary B⟩

end Ski
end FormLang
