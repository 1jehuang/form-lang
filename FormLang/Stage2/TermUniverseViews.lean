import FormLang.Stage2.TermUniverseTower

/-!
# Interpreting signed observations

The window extension is defined *after* the scalar graph and the tower.
Actual functions need only behave correctly on actual arguments, not on
the larger upper bound. The syntactic observations recorded at product
nodes are an auxiliary induction invariant for proving this equality.
-/
namespace FormLang.Stage2.TermKernel.TermAlgebra.Ordered.Tables.Guarded

open OrderedAlgebra SeparatedAlgebra

variable {p : Window} {s : Simple} {a b x : D} {X Z : D → Prop} {Y : D → D → Prop}

namespace Window

def typ : Window → D → Prop
  | .small s => Simple.Has Scalar s
  | .high n => codes (n+1)
  | .maps u v => fun f => ∀ x, u.typ x → v.typ (app f x)

theorem bounds (p : Window) : (∀ x, p.must x → p.typ x) ∧ (∀ x, p.typ x → p.may x) := by
  induction p with
  | small s =>
    constructor
    · rintro _ ⟨v, rfl⟩
      exact Simple.probe_has coherent v
    · exact fun _ _ => trivial
  | high => exact ⟨fun _ => lower, fun _ => upper⟩
  | maps _ _ ih ik =>
    exact ⟨fun _ f x hx => ik.1 _ (f x (ih.2 _ hx)),
      fun _ f x hx => ik.2 _ (f x (ih.1 _ hx))⟩

theorem has (h : p.must x) : p.typ x := p.bounds.1 x h

theorem possible (h : p.typ x) : p.may x := p.bounds.2 x h

end Window

structure Reflects (a : D) (X : D → Prop) : Prop where
  scalar : ∀ {b P}, Scalar b P → Near a b → X = fun _ => P
  window : ∀ {b p}, Matches b p → Near a b → X = p.typ

/-- Sorting of the domain supplies a sign that knows exactly whether
there is any argument. -/
def Link (a : D) (X : D → Prop) : Prop :=
  ∃ i, Signal a i ∧ (i.holds ↔ ∃ x, X x)

inductive View : Graph D where
  | atom {a : D} {P : Prop} : Scalar a P → View a (fun _ => P)
  | sort (n) : View (instanceD.univ n) (codes n)
  | maps {a b : D} {X : D → Prop} {Y : D → D → Prop} : View a X → (∀ x, X x → View (app b x) (Y x)) →
      Reflects (pair a b) (instanceD.sections X Y) → View (pair a b) (instanceD.sections X Y)

namespace View

theorem reflects (h : View a X) : Reflects a X := by
  cases h with
  | atom p =>
    constructor
    · intro _ _ q r
      rw [coherent.agree p q r]
    · intro _ _ sh r
      cases p.positive sh r
  | sort n =>
    constructor
    · exact fun q r => False.elim (q.not_sort r.flip)
    · intro _ _ sh r
      cases sh with
      | small k =>
        cases k with
        | prop => cases sort_near r; exact scalar_universe
        | arr => exact False.elim (pair_not_sort r.flip)
      | high => cases sort_near r; rfl
      | maps => exact False.elim (pair_not_sort r.flip)
  | maps _ _ refl => exact refl

theorem sort_eq (h : View a X) {n : Nat} (r : Near a (instanceD.univ n)) : X = codes n := by
  cases h with
  | atom p => exact False.elim (p.not_sort r)
  | sort => cases sort_near r; rfl
  | maps => exact False.elim (pair_not_sort r)

theorem agree (h : View a X) (k : View b Z) (r : Near a b) : X = Z := by
  induction h generalizing b Z with
  | atom p => exact (k.reflects.scalar p r.flip).symm
  | sort => exact (k.sort_eq r.flip).symm
  | maps _ _ view ih ik =>
    cases k with
    | atom q => exact view.scalar q r
    | sort => exact False.elim (pair_not_sort r)
    | maps dom fam _ =>
      obtain ⟨args, funs⟩ := pair_near r
      cases ih dom args
      have same := fun x hx => ik x hx (fam x hx) (near_app instanceD funs x)
      exact funext fun _ => propext ⟨fun f x hx => same x hx ▸ f x hx,
        fun f x hx => (same x hx).symm ▸ f x hx⟩

/-- Every typed fiber agrees with one of the fibers checked by a window.
For a finite shape this uses a join internal to the actual domain. -/
theorem tested_fiber (fam : ∀ x, p.typ x → View (app b x) (Y x)) (hx : p.typ x) :
    ∃ y, p.tests y ∧ p.typ y ∧ Y x = Y y := by
  cases p with
  | high | maps => exact ⟨x, Window.possible hx, hx, rfl⟩
  | small s =>
    obtain ⟨v, hz⟩ := Simple.covered coherent hx
    have pin := Simple.probe_has (t := s) coherent v
    have hu := fam _ hz
    exact ⟨_, ⟨v, rfl⟩, pin, ((fam _ hx).agree hu (.inl (mono_right b (into_union_left _ _)))).trans
      ((fam _ pin).agree hu (.inl (mono_right b (into_union_right _ _)))).symm⟩

end View
end FormLang.Stage2.TermKernel.TermAlgebra.Ordered.Tables.Guarded
