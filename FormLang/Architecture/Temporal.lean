import Init

namespace FormLang.Architecture

/-- Infinite state sequence, indexed from zero. -/
abbrev Trace (α : Type u) := Nat → α

variable {α : Type u} {β : Type v} {τ : Trace α} {P Q R : α → Prop}

/-- Both suffix operators include the starting instant. -/
def always (τ : Trace α) (P : α → Prop) (start : Nat := 0) : Prop :=
  ∀ n, start ≤ n → P (τ n)

def eventually (τ : Trace α) (P : α → Prop) (start : Nat := 0) : Prop :=
  ∃ n, start ≤ n ∧ P (τ n)

def leadsTo (τ : Trace α) (P Q : α → Prop) : Prop :=
  ∀ n, P (τ n) → eventually τ Q n

/-- On every continuously enabled suffix, the action takes a step. -/
def weakFair (τ : Trace α) (enabled : α → Prop) (step : α → α → Prop) : Prop :=
  ∀ n, always τ enabled n → ∃ m, n ≤ m ∧ step (τ m) (τ (m + 1))

theorem leadsTo.of_imp (h : ∀ s, P s → Q s) : leadsTo τ P Q :=
  fun n hp => ⟨n, Nat.le_refl n, h _ hp⟩

theorem leadsTo.trans (h : leadsTo τ P Q) (g : leadsTo τ Q R) : leadsTo τ P R := by
  intro n hp
  obtain ⟨m, hnm, hq⟩ := h n hp
  obtain ⟨k, hmk, hr⟩ := g m hq
  exact ⟨k, Nat.le_trans hnm hmk, hr⟩

/-- Pending work persists or finishes, and its fair action finishes it. -/
theorem weakFair.progress {enabled : α → Prop} {step : α → α → Prop}
    (fair : weakFair τ enabled step)
    (ready : ∀ s, P s → ¬ Q s → enabled s)
    (persist : ∀ n, P (τ n) → ¬ Q (τ n) → P (τ (n + 1)) ∨ Q (τ (n + 1)))
    (finish : ∀ s t, P s → ¬ Q s → step s t → Q t) : leadsTo τ P Q := by
  intro n hp
  apply Classical.byContradiction
  intro never
  have absent : ∀ m, n ≤ m → ¬ Q (τ m) := fun m le hq => never ⟨m, le, hq⟩
  have pending : always τ P n := by
    intro m le
    induction le with
    | refl => exact hp
    | @step k hk ih =>
      exact (persist k ih (absent k hk)).resolve_right (absent _ (Nat.le.step hk))
  obtain ⟨m, le, fired⟩ := fair n fun k hk => ready _ (pending k hk) (absent k hk)
  exact absent _ (Nat.le.step le) (finish _ _ (pending m le) (absent m le) fired)

/-- Project progress through a state map with compatible trigger and goal. -/
theorem leadsTo.project (h : leadsTo τ P Q) (f : α → β) {A B : β → Prop}
    (trigger : ∀ s, A (f s) → P s) (goal : ∀ s, Q s → B (f s)) :
    leadsTo (f ∘ τ) A B := by
  intro n ha
  obtain ⟨m, le, hq⟩ := h n (trigger _ ha)
  exact ⟨m, le, goal _ hq⟩

end FormLang.Architecture
