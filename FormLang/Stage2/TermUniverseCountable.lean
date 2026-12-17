import FormLang.Stage2.TermUniverseBounds
import FormLang.Stage2.TermUniverseHullEval

/-!
# The countable interpretation and its set-size boundary

The *model* can be taken on `Nat`, even though the full-set hierarchy
used to obtain it cannot. This is a noncomputable interpretation, not a
decision procedure for truth. The set-size hypotheses remain explicit.
-/
namespace FormLang.Stage2.TermKernel

universe u

namespace Sizes
variable {V : Type u} (H : Sizes V)

include H in
/-- In particular there cannot be a `Sizes Nat`, even though transporting
its intended *model laws* to a countable carrier is possible. -/
theorem uncountable : ¬ ∃ f : V → Nat, Function.Injective f := by
  rintro ⟨f, hf⟩
  obtain ⟨g, hg⟩ := H.cuts.infinite
  apply H.cuts.grows (show 0 < 1 from Nat.zero_lt_one)
  exact ⟨fun x => g (f x.val), fun _ _ e => Subtype.ext (hf (hg e))⟩

/-- The truth comparison here is for *all* closed terms, not just
statements with a certificate supplied to the kernel. -/
theorem countable : ∃ N : Model Nat,
    (∃ p q, N.mem p (N.univ 0) ∧ N.mem q (N.univ 0) ∧
      (∀ x, ¬ N.mem x p) ∧ ∀ x, N.mem x q) ∧
    ∀ {a : Term}, a.Scoped 0 → ∀ ρ τ, N.Holds (N.eval ρ a) ↔
      H.interpretation.Holds (H.interpretation.eval τ a) := by
  obtain ⟨e, t, he, ht, bot, top⟩ := H.nontrivial (TermOpenOrder.algebra _)
  have ne : e ≠ t := by
    rintro rfl
    exact bot e (top e)
  obtain ⟨J⟩ := H.interpretation.exists_hull ne
  exact ⟨J.model, J.nontrivial he ht bot top, fun sc ρ τ => J.closed_holds sc ρ τ⟩

noncomputable def natModel : Model Nat := Classical.choose H.countable

theorem nat_nontrivial : ∃ p q, H.natModel.mem p (H.natModel.univ 0) ∧
    H.natModel.mem q (H.natModel.univ 0) ∧ (∀ x, ¬ H.natModel.mem x p) ∧
    ∀ x, H.natModel.mem x q := (Classical.choose_spec H.countable).1

theorem nat_truth {a : Term} (sc : a.Scoped 0) (ρ : Nat → Nat) (τ : Nat → TermOpenOrder.D (Label V)) :
    H.natModel.Holds (H.natModel.eval ρ a) ↔ H.interpretation.Holds (H.interpretation.eval τ a) :=
  (Classical.choose_spec H.countable).2 sc ρ τ

end Sizes

open CardinalCuts in
theorem exists_nat_of_bounds (κ : Nat → Type u) (inf : ∃ f : Nat → κ 0, Function.Injective f)
    (step : ∀ i, Smaller (κ i) (κ (i+1)))
    (regular : ∀ i {A : Type u} {B : A → Type u}, Smaller A (κ i) →
      (∀ x, Smaller (B x) (κ i)) → Smaller (Sigma B) (κ i))
    (strong : ∀ i {A : Type u}, Smaller A (κ i) → Smaller (A → Prop) (κ i)) :
    ∃ (N : Model Nat) (p q : Nat), N.mem p (N.univ 0) ∧ N.mem q (N.univ 0) ∧
      (∀ x, ¬ N.mem x p) ∧ ∀ x, N.mem x q := by
  let H := (ofBounds κ inf step regular strong).sizes
  exact ⟨H.natModel, H.nat_nontrivial⟩

end FormLang.Stage2.TermKernel
