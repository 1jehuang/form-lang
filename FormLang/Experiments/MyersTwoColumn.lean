import FormLang.Experiments.MyersEncoding

namespace FormLang.MyersTwoColumn

open MyersEncoding

/-- Two adjacent cells, returning the outgoing horizontal pair and final
vertical difference. The intermediate vertical difference is internal. -/
def step (v h₁ h₂ : Int) (e₁ e₂ : Bool) : (Int × Int) × Int :=
  let z₁ := cell v h₁ e₁
  let v₁ := z₁ - h₁
  let z₂ := cell v₁ h₂ e₂
  ((z₁ - v, z₂ - v₁), z₂ - h₂)

/-- The intermediate difference cancels, even without bounds on the inputs. -/
theorem conservation (v h₁ h₂ : Int) (e₁ e₂ : Bool) :
    let r := step v h₁ h₂ e₁ e₂
    r.2 = v + r.1.1 + r.1.2 - h₁ - h₂ := by
  simp only [step]
  omega

theorem outgoing_determines_vertical (v h₁ h₂ : Int) (e₁ e₂ f₁ f₂ : Bool)
    (same : (step v h₁ h₂ e₁ e₂).1 = (step v h₁ h₂ f₁ f₂).1) :
    (step v h₁ h₂ e₁ e₂).2 = (step v h₁ h₂ f₁ f₂).2 := by
  rw [conservation, conservation v h₁ h₂ f₁ f₂, same]

/-- A single test recovers both inputs: with zero incoming vertical
and two matches, both northwest-relative cell costs are zero. -/
theorem probe (h₁ h₂ : Int) (a : -1 ≤ h₁ ∧ h₁ ≤ 1) (b : -1 ≤ h₂ ∧ h₂ ≤ 1) :
    step 0 h₁ h₂ true true = ((0, h₁), -h₂) := by
  simp [step, cell]
  omega

theorem distinguishable (h₁ h₂ k₁ k₂ : Int)
    (a : -1 ≤ h₁ ∧ h₁ ≤ 1) (b : -1 ≤ h₂ ∧ h₂ ≤ 1)
    (c : -1 ≤ k₁ ∧ k₁ ≤ 1) (d : -1 ≤ k₂ ∧ k₂ ≤ 1)
    (different : (h₁, h₂) ≠ (k₁, k₂)) :
    step 0 h₁ h₂ true true ≠ step 0 k₁ k₂ true true := by
  rw [probe _ _ a b, probe _ _ c d]
  simpa using different

end FormLang.MyersTwoColumn
