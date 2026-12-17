import FormLang.Stage2.TermUniverseOrder
import FormLang.Stage2.TermUniverseMembership

/-!
# Two probes for the universe of propositions

A product over propositions is given a scalar extension from its action on
the two bit codes. An extra, marked copy of each scalar product connects
it to its correct bit by inclusions. Truth need not be a continuous or
representable function. We prove it agrees on comparable scalar codes.

This graph also includes products over the realizers of any one scalar
proposition. This is not yet closure under arbitrary higher domains.
-/
namespace FormLang.Stage2.TermKernel.OrderedAlgebra

open SeparatedAlgebra
universe u
variable {D : Type u} [LE D] (A : OrderedAlgebra D)

/-- Keep the original product and also allow the matching marked copy. -/
inductive Stamp (a b : D) (P : Prop) : D → Prop where
  | raw : Stamp a b P (A.prod a b)
  | marked {v} : P = (v = true) → Stamp a b P (A.bridge a b v)

/-- The proposition argument records the entire extension. No selection
of an individual realizer for a true proposition is involved. -/
inductive Truth : D → Prop → Prop where
  | bit (v) : Truth (A.bit v) (v = true)
  | pi {a b z P} {Q : D → Prop} : Truth a P → (P → ∀ x, Truth (A.app b x) (Q x)) →
      A.Stamp a b (P → ∀ x, Q x) z → Truth z (P → ∀ x, Q x)
  | all {b z} {Q : Bool → Prop} : (∀ v, Truth (A.app b (A.bit v)) (Q v)) →
      A.Stamp (A.univ 0) b (∀ v, Q v) z → Truth z (∀ v, Q v)

/-- A graph of scalar extensions, ready for stratified decoding. -/
def scalars : Graph D := fun a X => ∃ P, A.Truth a P ∧ X = fun _ => P

variable {A} {x y z a b c d : D} {v : Bool} {P Q : Prop} {n : Nat}

def Near (x y : D) : Prop := x ≤ y ∨ y ≤ x

theorem Near.flip (h : Near x y) : Near y x := Or.symm h

theorem near_app (A : OrderedAlgebra D) (h : Near b d) (x : D) :
    Near (A.app b x) (A.app d x) :=
  h.imp (fun le => A.app_mono le (A.refl x)) (fun le => A.app_mono le (A.refl x))

namespace Stamp

theorem lower (h : A.Stamp a b P x) : A.prod a b ≤ x := by
  cases h with
  | raw => exact A.refl _
  | marked _ => exact A.prod_le_bridge ..

theorem project (h : A.Stamp a b P x) (le : A.prod c d ≤ x) : c ≤ a ∧ d ≤ b := by
  cases h with
  | raw => exact A.prod_le le
  | marked _ => exact A.prod_le (A.bridge_prod le)

theorem compare (h : A.Stamp a b P x) (k : A.Stamp c d Q y) (rel : Near x y) :
    Near a c ∧ Near b d := by
  rcases rel with le | le
  · have p := k.project (A.trans h.lower le)
    exact ⟨.inl p.1, .inl p.2⟩
  · have p := h.project (A.trans k.lower le)
    exact ⟨.inr p.1, .inr p.2⟩

theorem bit (h : A.Stamp a b P x) (rel : Near x (A.bit v)) : P = (v = true) := by
  rcases rel with le | le
  · exact False.elim (A.prod_not_le_bit _ _ _ (A.trans h.lower le))
  cases h with
  | raw => exact False.elim (A.bit_not_le_prod _ _ _ le)
  | marked eq => cases A.bridge_bit le; exact eq

theorem not_sort (h : A.Stamp a b P x) : ¬ Near x (A.univ n) := by
  rintro (le | le)
  · exact A.prod_not_le_univ _ _ _ (A.trans h.lower le)
  cases h with
  | raw => exact A.univ_not_le_prod _ _ _ le
  | marked _ => exact A.univ_not_le_bridge _ _ _ _ le

theorem raw_inv (h : A.Stamp a b P x) (eq : x = A.prod c d) : a = c ∧ b = d := by
  cases h with
  | raw => exact A.prod_inj eq
  | @marked v _ =>
    exact False.elim (A.bit_not_le_prod v c d (eq ▸ A.bit_le_bridge a b v))

end Stamp

namespace Truth

theorem bit_eq (h : A.Truth x P) (rel : Near x (A.bit v)) : P = (v = true) := by
  cases h with
  | bit _ => rcases rel with le | le <;> cases A.bit_le le <;> rfl
  | pi _ _ stamp | all _ stamp => exact stamp.bit rel

theorem not_sort (h : A.Truth x P) : ¬ Near x (A.univ n) := by
  cases h with
  | bit _ => exact fun e => e.elim (A.bit_not_le_univ _ _) (A.univ_not_le_bit _ _)
  | pi _ _ stamp | all _ stamp => exact stamp.not_sort

/-- Monotone observation cannot change a *defined* truth value while it
stays inside this graph. No corresponding claim holds for arbitrary codes. -/
theorem agree (h : A.Truth x P) (k : A.Truth y Q) (rel : Near x y) : P = Q := by
  induction h generalizing y Q with
  | bit _ => exact (k.bit_eq rel.flip).symm
  | pi dom fam stamp ih ik =>
    cases k with
    | bit _ => exact stamp.bit rel
    | pi dom' fam' stamp' =>
      obtain ⟨args, funs⟩ := stamp.compare stamp' rel
      cases ih dom' args
      exact propext ⟨
        fun f p x => ik p x (fam' p x) (near_app A funs x) ▸ f p x,
        fun f p x => (ik p x (fam' p x) (near_app A funs x)).symm ▸ f p x⟩
    | all _ stamp' => exact False.elim (dom.not_sort (stamp.compare stamp' rel).1)
  | all fam stamp ih =>
    cases k with
    | bit _ => exact stamp.bit rel
    | pi dom _ stamp' => exact False.elim (dom.not_sort (stamp'.compare stamp rel.flip).1)
    | all fam' stamp' =>
      have funs := (stamp.compare stamp' rel).2
      exact propext ⟨
        fun f v => ih v (fam' v) (near_app A funs _) ▸ f v,
        fun f v => (ih v (fam' v) (near_app A funs _)).symm ▸ f v⟩

theorem graph (h : A.Truth x P) : A.scalars x (fun _ => P) := ⟨_, h, rfl⟩

theorem connected (h : A.Truth x P) :
    ∃ (v : Bool) (y : D), x ≤ y ∧ A.bit v ≤ y ∧ A.Truth y P := by
  obtain ⟨v, eq⟩ : ∃ v : Bool, P = (v = true) := by
    by_cases p : P
    · exact ⟨true, propext ⟨fun _ => rfl, fun _ => p⟩⟩
    · exact ⟨false, propext ⟨fun hp => False.elim (p hp), fun e => nomatch e⟩⟩
  cases h with
  | bit w => exact ⟨w, _, A.refl _, A.refl _, .bit _⟩
  | pi dom family stamp =>
    cases stamp with
    | raw => exact ⟨v, _, A.prod_le_bridge .., A.bit_le_bridge .., .pi dom family (.marked eq)⟩
    | marked e => exact ⟨_, _, A.refl _, A.bit_le_bridge .., .pi dom family (.marked e)⟩
  | all family stamp =>
    cases stamp with
    | raw => exact ⟨v, _, A.prod_le_bridge .., A.bit_le_bridge .., .all family (.marked eq)⟩
    | marked e => exact ⟨_, _, A.refl _, A.bit_le_bridge .., .all family (.marked e)⟩

end Truth

theorem scalars_separated (A : OrderedAlgebra D) : A.Separated A.scalars := by
  constructor
  · rintro x X Y ⟨P, p, rfl⟩ ⟨Q, q, rfl⟩
    cases p.agree q (.inl (A.refl x))
    rfl
  · rintro n X ⟨_, h, _⟩
    exact h.not_sort (.inl (A.refl _))

end FormLang.Stage2.TermKernel.OrderedAlgebra
