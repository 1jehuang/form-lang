import FormLang.Stage2.TermUniverseProbes

/-!
# A common realizer throughout the positive hierarchy

Suppose a self-returning realizer belongs to the ground universe and to
all inhabited ground extensions. It then belongs to *every* inhabited
decoded extension. In particular a family of individually inhabited
sorted fibers has a single section. This is a consequence of the concrete
algebra and graph, not a change to the pointwise law for an arbitrary `f`.
No formation at level zero is inferred from this fact.
-/
namespace FormLang.Stage2.TermKernel

namespace SeparatedAlgebra

universe u
variable {D : Type u} (A : SeparatedAlgebra D) (G : Graph D) (p : D)

/-- A ground witness common to every nonempty fiber. The operation on it
is specified on *all* inputs, not only well-sorted ones. -/
structure Pointed : Prop where
  fixed : ∀ x, A.app p x = p
  code : carrier G p
  ground : ∀ {a X x}, G a X → X x → X p

variable {A G p} {a b x : D} {X : D → Prop} {i j : Nat}

namespace Pointed

variable (pt : A.Pointed G p)
include pt

theorem at_level (n : Nat) : carrier (A.level G n) p := by
  obtain ⟨X, hx⟩ := pt.code
  exact ⟨X, level_ground hx n⟩

/-- The domain need not itself be inhabited. The empty-domain case
requires no evidence at any fiber. -/
theorem at_decode (h : A.Decode G a X) (inh : X x) : X p := by
  induction h generalizing x with
  | ground h => exact pt.ground h inh
  | sort n => exact pt.at_level n
  | pi _ _ _ _ ih =>
    intro y hy
    rw [pt.fixed]
    exact ih y hy (inh y hy)

theorem realizes (inh : A.realizes G x a) : A.realizes G p a := by
  obtain ⟨X, h, hx⟩ := inh
  exact ⟨X, h, pt.at_decode h hx⟩

/-- A specific section, even if no rule selecting from arbitrary
nonempty predicates on the carrier is available. -/
theorem section_iff {P : D → Prop} {Q : D → D → Prop}
    (family : ∀ y, P y → A.Decode G (A.app b y) (Q y)) :
    A.sections P Q p ↔ ∀ y, P y → ∃ z, Q y z := by
  constructor
  · exact fun h y hy => ⟨_, h y hy⟩
  · intro h y hy
    obtain ⟨z, hz⟩ := h y hy
    rw [pt.fixed]
    exact pt.at_decode (family y hy) hz

/-- The usual product equivalence is still needed, in both directions.
The extra point structure removes the existential over candidate sections. -/
theorem product_iff (sep : A.Separated G) (inv : A.Inverts G)
    (dom : A.realizes G a (A.univ i))
    (family : ∀ y, A.realizes G y a → A.realizes G (A.app b y) (A.univ j)) :
    (∃ f, A.realizes G f (A.prod a b)) ↔
      ∀ y, A.realizes G y a → ∃ z, A.realizes G z (A.app b y) := by
  constructor
  · rintro ⟨f, hf⟩ y hy
    exact ⟨_, (realizes_product sep inv dom family).mp hf y hy⟩
  · intro h
    refine ⟨p, (realizes_product sep inv dom family).mpr ?_⟩
    intro y hy
    obtain ⟨_, hz⟩ := h y hy
    rw [pt.fixed]
    exact pt.realizes hz

end Pointed
end SeparatedAlgebra

namespace TermAlgebra.Ordered

open SeparatedAlgebra OrderedAlgebra

/-- `tag 1` is a proposition code as well as a universal default witness.
The condition on ground extensions follows from their scalar definition. -/
theorem pointed : instanceD.Pointed instanceD.scalars instanceD.top where
  fixed := app_tag 1
  code := (Truth.bit true).in_scalars
  ground := by
    rintro a X x ⟨_, _, rfl⟩ hx
    exact hx

theorem common_witness {a x : D} (h : instanceD.mem x a) : instanceD.mem instanceD.top a :=
  pointed.realizes h

theorem inhabited_product {a b : D} {i j : Nat} (dom : instanceD.mem a (instanceD.univ i))
    (family : ∀ y, instanceD.mem y a → instanceD.mem (instanceD.app b y) (instanceD.univ j)) :
    (∃ f, instanceD.mem f (instanceD.prod a b)) ↔
      ∀ y, instanceD.mem y a → ∃ z, instanceD.mem z (instanceD.app b y) :=
  pointed.product_iff instanceD.scalars_separated instanceD.scalars_invert dom family

end TermAlgebra.Ordered
end FormLang.Stage2.TermKernel
