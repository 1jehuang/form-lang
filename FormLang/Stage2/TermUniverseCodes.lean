import FormLang.Stage2.TermUniverseBase

/-!
# Stratified decoding of dependent products

A graph associates a code with its extension, a predicate on realizers. The
zero graph is a parameter here. At each successor we keep the old graph,
name its domain by a new universe code, and close under dependent products.
Only the constructor tree of a *derivation* is inductive. In particular, a
family need not be inspected off the extension of the domain code.

A zero-graph code may itself look like a product. We reserve such codes for
the zero graph while constructing the positive levels. This makes decoding
functional without any recursion through the zero graph. Below, one-step
inversion of the reserved codes suffices to **remove** this restriction on
product formation. There is no fixed-point or model existence assumption.
-/
namespace FormLang.Stage2.TermKernel.SeparatedAlgebra

universe u

abbrev Graph (D : Type u) := D → (D → Prop) → Prop

variable {D : Type u} (A : SeparatedAlgebra D) (G : Graph D)

/-- All realizers that send every argument into its indicated fiber. -/
def sections (X : D → Prop) (Y : D → D → Prop) (f : D) : Prop :=
  ∀ x, X x → Y x (A.app f x)

def carrier (B : Graph D) (x : D) : Prop := ∃ X, B x X

/-- One positive layer over the previous graph `B`. -/
inductive Layer (n : Nat) (B : Graph D) : Graph D where
  | prior {a X} : B a X → Layer n B a X
  | sort : Layer n B (A.univ n) (carrier B)
  | pi {a b X} {Y : D → D → Prop} : ¬ carrier G (A.prod a b) → Layer n B a X →
      (∀ x, X x → Layer n B (A.app b x) (Y x)) →
      Layer n B (A.prod a b) (A.sections X Y)

/-- Cumulative levels. There is no identification of a universe with itself. -/
def level : Nat → Graph D
  | 0 => G
  | n+1 => A.Layer G n (level n)

/-- Forget the bound on a derivation, retaining the actual extensions of
all the universe codes. This auxiliary judgment is not a new universe. -/
inductive Decode : Graph D where
  | ground {a X} : G a X → Decode a X
  | sort (n) : Decode (A.univ n) (carrier (A.level G n))
  | pi {a b X} {Y : D → D → Prop} : ¬ carrier G (A.prod a b) → Decode a X →
      (∀ x, X x → Decode (A.app b x) (Y x)) → Decode (A.prod a b) (A.sections X Y)

/-- Base-data separation only. No products or universes are required of `G`. -/
structure Separated : Prop where
  functional : ∀ {a X Y}, G a X → G a Y → X = Y
  noSort : ∀ {n X}, ¬ G (A.univ n) X

variable {A G} {a b c : D} {X Y Z : D → Prop} {n m : Nat}

theorem level_raise (le : n ≤ m) (h : A.level G n a X) : A.level G m a X := by
  induction le with
  | refl => exact h
  | step _ ih => exact Layer.prior ih

theorem level_ground (h : G a X) (n : Nat) : A.level G n a X :=
  level_raise (Nat.zero_le n) (show A.level G 0 a X from h)

theorem level_sort (A : SeparatedAlgebra D) (G : Graph D) (n : Nat) :
    A.level G (n+1) (A.univ n) (carrier (A.level G n)) := Layer.sort

theorem decode_level (h : A.level G n a X) : A.Decode G a X := by
  induction n generalizing a X with
  | zero => exact .ground h
  | succ n ih =>
    change A.Layer G n (A.level G n) a X at h
    induction h with
    | prior h => exact ih h
    | sort => exact .sort n
    | pi free _ _ dom family => exact .pi free dom family

namespace Decode

variable (sep : A.Separated G)
include sep

theorem ground_inv (h : A.Decode G a X) (g : G a Y) : X = Y := by
  cases h with
  | ground e => exact sep.functional e g
  | sort _ => exact False.elim (sep.noSort g)
  | pi free _ _ => exact False.elim (free ⟨_, g⟩)

theorem sort_inv (h : A.Decode G a X) (eq : a = A.univ n) :
    X = carrier (A.level G n) := by
  cases h with
  | ground g => exact False.elim (sep.noSort (eq ▸ g))
  | sort m => cases A.univ_inj eq; rfl
  | pi _ _ _ => exact False.elim (A.prod_ne_univ _ _ _ eq)

omit sep in
theorem pi_inv (h : A.Decode G c Z) (eq : c = A.prod a b)
    (free : ¬ carrier G (A.prod a b)) :
    ∃ P, ∃ Q : D → D → Prop, A.Decode G a P ∧ (∀ x, P x → A.Decode G (A.app b x) (Q x)) ∧
      Z = A.sections P Q := by
  cases h with
  | ground g => exact False.elim (free ⟨_, eq ▸ g⟩)
  | sort _ => exact False.elim (A.prod_ne_univ _ _ _ eq.symm)
  | pi _ dom family =>
    obtain ⟨rfl, rfl⟩ := A.prod_inj eq
    exact ⟨_, _, dom, family, rfl⟩

/-- The same code has the same extension across all levels, even when its
family is assigned quite different predicates outside the domain. -/
theorem unique (h : A.Decode G a X) (k : A.Decode G a Y) : X = Y := by
  induction h generalizing Y with
  | ground g => exact (ground_inv sep k g).symm
  | sort n => exact (sort_inv sep k rfl).symm
  | pi free _ _ dom family =>
    obtain ⟨P, Q, hP, hQ, rfl⟩ := k.pi_inv rfl free
    cases dom hP
    exact funext fun f => propext ⟨
      fun hf x hx => family x hx (hQ x hx) ▸ hf x hx,
      fun hf x hx => (family x hx (hQ x hx)).symm ▸ hf x hx⟩

end Decode

/-- Inversion of a reserved product. The base may certify a family just on
probes, so the conclusion about all its fibers is needed only when every
actual fiber decodes. No common bound or formation closure is assumed. -/
def Inverts (A : SeparatedAlgebra D) (G : Graph D) : Prop :=
  ∀ {a b Z}, G (A.prod a b) Z → ∃ X, A.Decode G a X ∧
    ((∀ x, X x → carrier (A.Decode G) (A.app b x)) →
      ∃ Y : D → D → Prop, (∀ x, X x → G (A.app b x) (Y x)) ∧ Z = A.sections X Y)

/-- Restore the unrestricted product rule at every positive level. -/
theorem level_pi (sep : A.Separated G) (inv : A.Inverts G)
    {P : D → Prop} {Q : D → D → Prop} (dom : A.level G (n+1) a P)
    (family : ∀ x, P x → A.level G (n+1) (A.app b x) (Q x)) :
    A.level G (n+1) (A.prod a b) (A.sections P Q) := by
  by_cases reserved : carrier G (A.prod a b)
  · obtain ⟨Z, hz⟩ := reserved
    obtain ⟨X, hX, fibers⟩ := inv hz
    cases Decode.unique sep (decode_level dom) hX
    obtain ⟨Y, hY, rfl⟩ := fibers fun x hx => ⟨_, decode_level (family x hx)⟩
    have same (x) (hx : P x) : Q x = Y x :=
      Decode.ground_inv sep (decode_level (family x hx)) (hY x hx)
    have eq : A.sections P Q = A.sections P Y := funext fun f => propext ⟨
      fun hf x hx => same x hx ▸ hf x hx,
      fun hf x hx => (same x hx).symm ▸ hf x hx⟩
    rw [eq]
    exact level_ground hz _
  · exact Layer.pi reserved dom family

end FormLang.Stage2.TermKernel.SeparatedAlgebra
