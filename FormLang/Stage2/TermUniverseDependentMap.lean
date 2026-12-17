import FormLang.Stage2.TermUniverseDependent

/-! Exact coverage at a dependent function space. The tests used for
discrimination are scalar formulas, not executable equality tests on
arbitrary semantic inputs. The unselected branch can have an entirely
different type or even fail to have any type at all. -/
namespace FormLang.Stage2.TermKernel.TermAlgebra.Ordered.Tables.Dependent.Test

open OrderedAlgebra Palette

variable {A : Test} {B : A.V → Test} {L : Scalars} {x : D}

namespace Sound

variable (a : A.Sound L) (b : ∀ i, (B i).Sound L)
include a b

private theorem lookup (f : A.Tuple B) (is : List A.V) {v : A.V} (hx : A.index L x v)
    (inList : v ∈ is) : (B v).index L (A.pick B f is x) (f v) := by
  induction is with
  | nil => contradiction
  | cons i _ ih =>
    rw [pick]
    have check := a.check hx i
    by_cases eq : v = i
    · subst i
      have yes : L (A.check v x) (true = true) := by
        rw [show (true = true) = (v = v) from propext ⟨fun _ => rfl, fun _ => rfl⟩]
        exact check
      exact (b v).choose yes ((b v).probe _)
    · have no : L (A.check i x) (false = true) := by
        rw [show (false = true) = (v = i) from propext ⟨(fun e => nomatch e), fun e => False.elim (eq e)⟩]
        exact check
      exact (b v).choose no (ih ((List.mem_cons.mp inList).resolve_left eq))

private theorem testing (h : Flexible L) (f g : A.Tuple B) (is : List A.V)
    (hx : (A.pi B).index L x f) : L (A.inspect B g is x) (∀ i ∈ is, f i = g i) := by
  induction is with
  | nil =>
    have eq : (true = true) = (∀ i ∈ ([] : List A.V), f i = g i) := by simp
    exact eq ▸ h.atom true
  | cons i is ih =>
    have check := (b i).check (hx _ i (a.probe i)) (g i)
    have eq : (f i = g i ∧ ∀ j ∈ is, f j = g j) = (∀ j ∈ i :: is, f j = g j) := by
      apply propext
      constructor
      · rintro ⟨hi, rest⟩ j hj
        cases hj with
        | head => exact hi
        | tail _ ht => exact rest j ht
      · exact fun all => ⟨all i (.head _), fun j hj => all j (.tail _ hj)⟩
    exact eq ▸ h.conjoins check ih

theorem pi (h : Flexible L) : (A.pi B).Sound L where
  probe := by
    intro f x i hx
    change (B i).index L (app (lam (A.pick B f A.stock.values)) x) (f i)
    rw [app_lam (A.pick_cont B f _)]
    exact lookup a b f _ hx (A.stock.covers _)
  check := by
    intro x f hx g
    have eq : (∀ i ∈ A.stock.values, f i = g i) = (f = g) :=
      propext ⟨fun all => funext fun i => all i (A.stock.covers _), fun eq _ _ => by rw [eq]⟩
    exact eq ▸ testing a b h f g _ hx
  agree := by
    intro x y f g hx hy cmp
    exact funext fun i => (b i).agree (hx _ i (a.probe i)) (hy _ i (a.probe i))
      (near_app instanceD cmp _)
  join := by
    intro x y f hx hy z i hz
    rw [app_union]
    exact (b i).join (hx z i hz) (hy z i hz)
  choose := by
    intro p v g f hp hx z i hz
    rw [app_select]
    exact (b i).choose hp (hx z i hz)

/-- The right side is ordinary pointwise membership, with the value
index obtained from the argument rather than given to the function. -/
theorem sections : (A.pi B).has L x ↔ ∀ y i, A.index L y i → (B i).has L (app x y) := by
  constructor
  · rintro ⟨f, hf⟩ y i hy
    exact ⟨_, hf y i hy⟩
  · intro typed
    have vals (i) := typed _ i (a.probe i)
    refine ⟨fun i => Classical.choose (vals i), ?_⟩
    intro y i hy
    obtain ⟨v, hv⟩ := typed y i hy
    obtain ⟨w, hw⟩ := typed _ i (a.join hy (a.probe i))
    have left := (b i).agree hv hw (.inl (mono_right x (into_union_left _ _)))
    have right := (b i).agree (Classical.choose_spec (vals i)) hw
      (.inl (mono_right x (into_union_right _ _)))
    exact (congrArg ((B i).index L (app x y)) (left.trans right.symm)).mp hv

end Sound
end FormLang.Stage2.TermKernel.TermAlgebra.Ordered.Tables.Dependent.Test
