import FormLang.Stage2.TermUniverseCover
import FormLang.Stage2.TermSortedFactors

/-!
# Positive universes over the dependent small graph

Level zero of the *auxiliary* tower is the first positive universe, so
`U 0` is a small code and the first new sort is `U 1`. A view records
agreement with all comparable small observations, not just the given
code. This enables comparison of actual fibers at arbitrary arguments.
-/
namespace FormLang.Stage2.TermKernel.TermAlgebra.Ordered.Tables.Dependent

open SeparatedAlgebra OrderedAlgebra Palette

/-- Leave the even colors above two free for the symbolic selectors. -/
def large : SeparatedAlgebra D :=
  { base with
    univ := fun i => U (i+1)
    univ_inj := by intro _ _ h; have := tag_inj h; omega
    univ_ne_bot := by intro _ h; have := tag_inj h; omega
    univ_ne_top := by intro _ h; have := tag_inj h; omega
    prod_ne_univ := fun a b i => pair_ne a b _ (by omega) }

def graph : Graph D := fun a X => ∃ t, Small a t ∧ X = denote Truth t

theorem separated : large.Separated graph where
  functional := by
    rintro _ _ _ ⟨_, h, rfl⟩ ⟨_, k, rfl⟩
    rw [h.compare k (le_refl _)]
  noSort := by
    rintro n _ ⟨_, h, _⟩
    exact h.not_high (n := n) (.inl (le_refl _))

theorem first_level : carrier (large.level graph 0) = Codes := by
  exact funext fun _ => propext ⟨fun ⟨_, t, h, _⟩ => ⟨t, h⟩, fun ⟨t, h⟩ => ⟨_, t, h, rfl⟩⟩

def Reflect (x : D) (X : D → Prop) : Prop :=
  ∀ {y t}, Small y t → Near x y → X = denote Truth t

/-- Witnesses of regular extension. The extra condition on a product
will follow by induction on the *other*, possibly small, code. -/
inductive View : Graph D where
  | small {a t} : Small a t → View a (denote Truth t)
  | sort (n) : View (U (n+1)) (carrier (large.level graph n))
  | pi {a b X} {Y : D → D → Prop} : View a X → (∀ x, X x → View (app b x) (Y x)) →
      Reflect (pair a b) (large.sections X Y) → View (pair a b) (large.sections X Y)

variable {x y a b : D} {X Z : D → Prop} {Y : D → D → Prop} {A : Test} {n : Nat}

namespace View

theorem reflect (h : View x X) : Reflect x X := by
  cases h with
  | small k => exact fun s rel => congrArg (denote Truth) (k.agree s rel)
  | sort n => exact fun s rel => False.elim (s.not_high rel.flip)
  | pi _ _ ok => exact ok

theorem sort_eq (h : View x X) (rel : Near x (U (n+1))) : X = carrier (large.level graph n) := by
  cases h with
  | small k => exact False.elim (k.not_high rel)
  | sort m =>
    rcases rel with h | h <;> have := tag_le h <;> cases (show m = n by omega) <;> rfl
  | pi => exact False.elim (pair_not_sort (n := 2*(n+1)) rel)

theorem agree (h : View x X) (k : View y Z) (rel : Near x y) : X = Z := by
  induction h generalizing y Z with
  | small t => exact (k.reflect t rel.flip).symm
  | sort => exact (k.sort_eq rel.flip).symm
  | pi _ _ view ih ik =>
    cases k with
    | small t => exact view t rel
    | sort n => exact False.elim (pair_not_sort (n := 2*(n+1)) rel)
    | pi dom fam _ =>
      obtain ⟨args, funs⟩ := pair_near rel
      cases ih dom args
      have same := fun x hx => ik x hx (fam x hx) (near_app instanceD funs x)
      exact funext fun _ => propext ⟨fun f x hx => same x hx ▸ f x hx,
        fun f x hx => (same x hx).symm ▸ f x hx⟩

/-- Transport an actual sorted fiber to the one tested at the corresponding
finite probe. Neither the realizer nor the fiber is given by a table. -/
theorem fiber (ok : A.Sound Truth) (fam : ∀ x, A.has Truth x → View (app b x) (Y x))
    {i : A.V} (hx : A.index Truth x i) : Y x = Y (A.probe i) := by
  have probe := ok.probe i
  have upper := fam _ ⟨_, ok.join hx probe⟩
  exact ((fam _ ⟨i, hx⟩).agree upper (.inl (mono_right b (into_union_left _ _)))).trans
    ((fam _ ⟨i, probe⟩).agree upper (.inl (mono_right b (into_union_right _ _)))).symm

theorem named_fiber (fam : ∀ x, Codes x → View (app b x) (Y x)) (hx : Codes x) :
    ∃ y, Named y ∧ Y x = Y y :=
  hx.transfer fun ht hu le => (fam _ ht).agree (fam _ hu) (.inl (mono_right b le))

end View
end FormLang.Stage2.TermKernel.TermAlgebra.Ordered.Tables.Dependent
