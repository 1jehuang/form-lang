import FormLang.Stage2.TermUniverseFunctions
import FormLang.Stage2.TermUniverseTruth

/-!
# A basis theorem for the finite types over propositions

At every finite simple type, each actual argument is joined within the
same type to a canonical probe. The proof covers higher-order domains
and all realizers on the given carrier. No restriction of the function
space to tabulated or denotable elements is imposed.
-/
namespace FormLang.Stage2.TermKernel.TermAlgebra.Ordered.Tables

open OrderedAlgebra

/-- Comparable scalar observations agree. Joining observations of the
same truth remains inside the scalar graph. -/
structure Coherent (L : Scalars) : Prop extends Logic L where
  agree : ∀ {x y P Q}, L x P → L y Q → Near x y → P = Q
  union : ∀ {x y P}, L x P → L y P → L (unionD x y) P

inductive Simple where
  | prop
  | arr (input output : Simple)

namespace Simple

def Value : Simple → Type
  | .prop => Bool
  | .arr a b => a.Value → b.Value

noncomputable def table : (t : Simple) → Table t.Value
  | .prop => Table.bool
  | .arr a b => a.table.arrow b.table

noncomputable def probe (t : Simple) := t.table.encode

/-- The typed extension, defined without quotienting any functions. -/
def Has (L : Scalars) : Simple → D → Prop
  | .prop, x => ∃ P, L x P
  | .arr a b, f => ∀ x, Has L a x → Has L b (app f x)

/-- The logical relation to the external finite space. -/
def Index (L : Scalars) : (t : Simple) → D → t.Value → Prop
  | .prop => fun x v => L x (v = true)
  | .arr a b => Maps (Index L a) (Index L b)

variable {L : Scalars} {x y : D} {t : Simple} {v w : t.Value}

theorem sound (h : Logic L) (t : Simple) : t.table.Sound L (Index L t) := by
  induction t with
  | prop => exact Table.bool_sound h
  | arr a b ih ik => exact ih.arrow ik h

theorem indexed (h : Logic L) (v : t.Value) : Index L t (t.probe v) v :=
  (sound h t).encoded v

theorem join_index (h : Coherent L) (hx : Index L t x v) (hy : Index L t y v) :
    Index L t (unionD x y) v := by
  induction t generalizing x y with
  | prop => exact h.union hx hy
  | arr a b _ ih =>
    intro u i hu
    rw [app_union]
    exact ih (hx u i hu) (hy u i hu)

theorem index_agree (h : Coherent L) (hx : Index L t x v) (hy : Index L t y w)
    (rel : Near x y) : v = w := by
  induction t generalizing x y with
  | prop =>
    have eq : (v = true) = (w = true) := h.agree hx hy rel
    exact Bool.eq_iff_iff.mpr (Iff.of_eq eq)
  | arr a b _ ih =>
    apply funext
    intro i
    have pin := indexed h.toLogic i
    exact ih (hx _ i pin) (hy _ i pin) (near_app instanceD rel _)

/-- Any function of the *ordinary pointwise extension* is accounted for
by exactly one extensional table. No input/output table is given a priori. -/
theorem has_iff (h : Coherent L) : Has L t x ↔ ∃ v, Index L t x v := by
  induction t generalizing x with
  | prop =>
    constructor
    · rintro ⟨P, hp⟩
      by_cases p : P
      · have eq : P = (true = true) := propext ⟨fun _ => rfl, fun _ => p⟩
        exact ⟨true, (congrArg (L x) eq).mp hp⟩
      · have eq : P = (false = true) := propext ⟨fun e => False.elim (p e), fun e => nomatch e⟩
        exact ⟨false, (congrArg (L x) eq).mp hp⟩
    · exact fun ⟨v, hv⟩ => ⟨_, hv⟩
  | arr a b ih ik =>
    constructor
    · intro typed
      have atIndex (u : D) (i : a.Value) (hu : Index L a u i) : ∃ w, Index L b (app x u) w :=
        ik.mp (typed u (ih.mpr ⟨i, hu⟩))
      have pins (i : a.Value) := atIndex _ i (indexed h.toLogic i)
      refine ⟨fun i => Classical.choose (pins i), ?_⟩
      intro u i hu
      obtain ⟨w, hw⟩ := atIndex u i hu
      obtain ⟨v, hv⟩ := atIndex _ i (join_index h hu (indexed h.toLogic i))
      have left := index_agree h hw hv (.inl (mono_right x (into_union_left _ _)))
      have right := index_agree h (Classical.choose_spec (pins i)) hv
        (.inl (mono_right x (into_union_right _ _)))
      exact (congrArg (Index L b (app x u)) (left.trans right.symm)).mp hw
    · rintro ⟨f, hf⟩ u hu
      obtain ⟨i, hi⟩ := ih.mp hu
      exact ik.mpr ⟨_, hf u i hi⟩

theorem probe_has (h : Coherent L) (v : t.Value) : Has L t (t.probe v) :=
  (has_iff h).mpr ⟨_, indexed h.toLogic v⟩

/-- This is a cover by comparable *typed* bridges, not an assertion that
all carrier elements are canonical or comparable. -/
theorem covered (h : Coherent L) (hx : Has L t x) :
    ∃ v, Has L t (unionD x (t.probe v)) := by
  obtain ⟨v, hv⟩ := (has_iff h).mp hx
  exact ⟨v, (has_iff h).mpr ⟨_, join_index h hv (indexed h.toLogic v)⟩⟩

end Simple
end FormLang.Stage2.TermKernel.TermAlgebra.Ordered.Tables
