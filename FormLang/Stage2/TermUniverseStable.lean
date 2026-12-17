import FormLang.Stage2.TermUniverseJoined

/-!
# Comparable observations of decoded types

For a decoded product we will need both its scalar and simple shape
inversion properties. `Stable` stores these properties at product nodes,
allowing comparison of two arbitrary fibers of the same family before
lifting the properties to the enclosing product. This is only an
auxiliary induction invariant, not an extra premise on decoded terms.
-/
namespace FormLang.Stage2.TermKernel.TermAlgebra.Ordered.Tables

open OrderedAlgebra SeparatedAlgebra

structure Reflects (a : D) (X : D → Prop) : Prop where
  formula : ∀ {b P}, Formula b P → Near a b → X = fun _ => P
  shape : ∀ {b s}, Shape b s → Near a b → X = Simple.Has Formula s

inductive Stable : Graph D where
  | ground {a P} : Formula a P → Stable a (fun _ => P)
  | sort (n) : Stable (instanceD.univ n) (carrier (instanceD.level graph n))
  | pi {a b X} {Y : D → D → Prop} : Stable a X → (∀ x, X x → Stable (app b x) (Y x)) →
      Reflects (pair a b) (instanceD.sections X Y) → Stable (pair a b) (instanceD.sections X Y)

namespace Stable

variable {a b x y : D} {X Z : D → Prop} {Y : D → D → Prop} {s : Simple} {n : Nat}

theorem reflects (h : Stable a X) : Reflects a X := by
  cases h with
  | ground p =>
    constructor
    · intro b P q r
      cases p.agree q r
      rfl
    · exact fun sh r => False.elim (p.not_shape sh r)
  | sort n =>
    constructor
    · exact fun q r => False.elim (q.not_sort r.flip)
    · intro b s sh r
      cases sh with
      | prop =>
        cases sort_near r
        exact funext fun _ => propext ⟨fun ⟨_, P, p, _⟩ => ⟨P, p⟩,
          fun ⟨P, p⟩ => ⟨_, P, p, rfl⟩⟩
      | arr => exact False.elim (pair_not_sort r.flip)
  | pi _ _ ok => exact ok

theorem sort_eq (h : Stable a X) (r : Near a (instanceD.univ n)) :
    X = carrier (instanceD.level graph n) := by
  cases h with
  | ground p => exact False.elim (p.not_sort r)
  | sort m => cases sort_near r; rfl
  | pi => exact False.elim (pair_not_sort r)

/-- Every sort contains a specific ground bit. -/
theorem sort_inhabited (h : Stable a X) (r : Near a (instanceD.univ n)) : X (bit true) := by
  rw [h.sort_eq r]
  exact ⟨_, level_ground (G := graph) (a := bit true) (X := fun _ => true = true)
    ⟨_, .atom true, rfl⟩ n⟩

/-- Comparison applies to fibers at different positive levels as well as
at level zero. No previous identification of their extensions is needed. -/
theorem agree (h : Stable a X) (k : Stable b Z) (r : Near a b) : X = Z := by
  induction h generalizing b Z with
  | ground p => exact (k.reflects.formula p r.flip).symm
  | sort _ => exact (k.sort_eq r.flip).symm
  | pi _ _ refl ih ik =>
    cases k with
    | ground q => exact refl.formula q r
    | sort _ => exact False.elim (pair_not_sort r)
    | pi dom family _ =>
      obtain ⟨args, funs⟩ := pair_near r
      cases ih dom args
      have same := fun x hx => ik x hx (family x hx) (near_app instanceD funs x)
      exact funext fun _ => propext ⟨fun f x hx => same x hx ▸ f x hx,
        fun f x hx => (same x hx).symm ▸ f x hx⟩

/-- A family can be arbitrary off the extension, since both legs of the
comparison go through a *typed* join. -/
theorem fiber_probe (fam : ∀ x, Simple.Has Formula s x → Stable (app b x) (Y x))
    (hx : Simple.Has Formula s x) : ∃ v, Y x = Y (s.probe v) := by
  obtain ⟨v, hz⟩ := Simple.covered Formula.coherent hx
  have hu := fam _ hz
  have hv := fam _ (Simple.probe_has Formula.coherent v)
  exact ⟨v, ((fam _ hx).agree hu (.inl (mono_right b (into_union_left _ _)))).trans
    (hv.agree hu (.inl (mono_right b (into_union_right _ _)))).symm⟩

end Stable
end FormLang.Stage2.TermKernel.TermAlgebra.Ordered.Tables
