import FormLang.Stage2.TermUniverseTries
import FormLang.Stage2.TermUniverseModel

/-!
# A nontrivial kernel model from cardinal inequalities

`Smaller A B` means that there is an injection from `A` to `B` but none
in the reverse direction. We require a strictly ascending sequence of
infinite cardinal bounds. Regularity is expressed by closure of the
smaller cardinals under small dependent sums, and the strong-limit
property by closure under powers. The bottom bound may be countable.

These are sufficient conditions, not axioms or a claim that such bounds
exist in Lean. All coding, application, quantification, and uniform
realizability laws have been derived, not included among the hypotheses.
-/
namespace FormLang.Stage2.TermKernel

universe u

namespace CardinalCuts

def Smaller (A B : Type u) : Prop :=
  (∃ f : A → B, Function.Injective f) ∧ ¬ ∃ g : B → A, Function.Injective g

variable {A B D : Type u}

theorem Smaller.down (h : Smaller B D) (f : A → B) (hf : Function.Injective f) : Smaller A D := by
  obtain ⟨⟨g, hg⟩, no⟩ := h
  refine ⟨⟨g ∘ f, fun _ _ e => hf (hg e)⟩, ?_⟩
  rintro ⟨k, hk⟩
  exact no ⟨f ∘ k, fun _ _ e => hk (hf e)⟩

theorem Smaller.one (h : ∃ f : Nat → A, Function.Injective f) : Smaller PUnit A := by
  obtain ⟨f, hf⟩ := h
  refine ⟨⟨fun _ => f 0, fun _ _ _ => rfl⟩, ?_⟩
  rintro ⟨g, hg⟩
  exact Nat.zero_ne_one (hf (hg (show g (f 0) = g (f 1) from rfl)))

def ofBounds (κ : Nat → Type u) (inf : ∃ f : Nat → κ 0, Function.Injective f)
    (step : ∀ i, Smaller (κ i) (κ (i+1)))
    (regular : ∀ i {A : Type u} {B : A → Type u}, Smaller A (κ i) →
      (∀ x, Smaller (B x) (κ i)) → Smaller (Sigma B) (κ i))
    (strong : ∀ i {A : Type u}, Smaller A (κ i) → Smaller (A → Prop) (κ i)) :
    CardinalCuts.{u} where
  cap := κ
  small i A := Smaller A (κ i)
  infinite := inf
  one := Smaller.one inf
  down f hf h := h.down f hf
  upper h := h.1
  next := step
  sum := regular _
  power := strong _

theorem exists_model (C : CardinalCuts.{u}) : ∃ (D : Type u) (M : Model D) (e t : D),
    M.mem e (M.univ 0) ∧ M.mem t (M.univ 0) ∧ (∀ x, ¬ M.mem x e) ∧ ∀ x, M.mem x t :=
  C.sizes.exists_model

end CardinalCuts

open CardinalCuts in
theorem exists_model_of_bounds (κ : Nat → Type u) (inf : ∃ f : Nat → κ 0, Function.Injective f)
    (step : ∀ i, Smaller (κ i) (κ (i+1)))
    (regular : ∀ i {A : Type u} {B : A → Type u}, Smaller A (κ i) →
      (∀ x, Smaller (B x) (κ i)) → Smaller (Sigma B) (κ i))
    (strong : ∀ i {A : Type u}, Smaller A (κ i) → Smaller (A → Prop) (κ i)) :
    ∃ (D : Type u) (M : Model D) (e t : D),
      M.mem e (M.univ 0) ∧ M.mem t (M.univ 0) ∧ (∀ x, ¬ M.mem x e) ∧ ∀ x, M.mem x t :=
  (ofBounds κ inf step regular strong).exists_model

end FormLang.Stage2.TermKernel
