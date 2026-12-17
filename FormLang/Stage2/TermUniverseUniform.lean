import FormLang.Stage2.TermUniverseProbeLaws

/-!
# Extracting a table from one realizer

Pointwise realization by `f r`, for every actual argument `r`, induces
one semantic result at each value of the domain. This does not choose a
new realizer at that value. It proves that the *original* `f` realizes
the extracted table. The same proof handles type families themselves.
-/
namespace FormLang.Stage2.TermKernel.Sizes

universe u
variable {V R : Type u} [LE R] (H : Sizes V) (L : NeutralOrder R (Label V))

def Has (A : V) (r : R) : Prop := ∃ v, H.Real L A r v

def mem (r a : R) : Prop := ∃ A, H.Code L a A ∧ H.Has L A r

variable {H L} {A : V} {B : V → V} {a b f r : R} {i j : Nat}

/-- Every argument and its probe have a typed join. The hypothesis
therefore applies at all three points needed to compare their outputs. -/
theorem induce (dom : H.level i A)
    (all : ∀ x r, H.Real L A r x → H.Has L (B x) (L.app f r)) :
    ∃ g : V → V, ∀ x r, H.Real L A r x → H.Real L (B x) (L.app f r) (g x) := by
  classical
  have atProbe (x) (hx : H.elems A x) := all x _ (real_probe L dom x hx)
  let g (x) := if hx : H.elems A x then Classical.choose (atProbe x hx) else H.tag 0
  refine ⟨g, ?_⟩
  intro x r hr
  have hp : H.Real L (B x) (L.app f (probe L A x)) (g x) := by
    rw [show g x = _ from dite_eq_left hr.value]
    exact Classical.choose_spec (atProbe x hr.value)
  have common := hr.join (real_probe L dom x hr.value)
  obtain ⟨_, top⟩ := all x _ common
  obtain ⟨_, val⟩ := all x r hr
  have e := (val.compare top (L.app_mono (L.refl _) (L.le_join_left _ _))).trans
    (hp.compare top (L.app_mono (L.refl _) (L.le_join_right _ _))).symm
  exact e ▸ val

theorem Fits.has_arrow (fit : H.Fits A B) : H.Has L (H.arrow A B) f ↔
    ∀ x r, H.Real L A r x → H.Has L (B x) (L.app f r) := by
  constructor
  · rintro ⟨v, h⟩ x r hr
    exact ⟨_, (fit.real_arrow.mp h).2 x hr.value r hr⟩
  · intro all
    have dom := Classical.choose_spec fit
    obtain ⟨g, typed⟩ := induce dom.1 all
    have valid (x) (hx : H.elems A x) : H.elems (B x) (g x) :=
      (typed x _ (real_probe L dom.1 x hx)).value
    refine ⟨H.table (H.elems A) g, fit.real_arrow.mpr ⟨⟨g, valid, rfl⟩, ?_⟩⟩
    intro x hx r hr
    rw [fit.get valid hx]
    exact typed x r hr

/-- Normalizing the empty and unrestricted fibers does not change the
uniform product predicate, even if there are no arguments. -/
theorem Fits.has_pi (fit : H.Fits A B) : H.Has L (H.pi A B) f ↔
    ∀ x r, H.Real L A r x → H.Has L (B x) (L.app f r) := by
  by_cases full : ∀ x, H.elems A x → B x = H.unit
  · rw [pi_unit full]
    constructor
    · intro _ x r hr
      rw [full x hr.value]
      exact ⟨_, real_unit.mpr rfl⟩
    · exact fun _ => ⟨_, real_unit.mpr rfl⟩
  by_cases bad : ∃ x, H.elems A x ∧ B x = H.void
  · rw [pi_void bad]
    obtain ⟨x, hx, eq⟩ := bad
    obtain ⟨_, dom, _⟩ := fit
    constructor
    · exact fun ⟨_, h⟩ => False.elim (no_void h)
    · intro all
      have hit := all x _ (real_probe L dom x hx)
      rw [eq] at hit
      obtain ⟨_, h⟩ := hit
      exact False.elim (no_void h)
  rw [pi, ite_eq_right full, ite_eq_right bad]
  exact fit.has_arrow

theorem mem_iff (h : H.Code L a A) : H.mem L r a ↔ H.Has L A r := by
  constructor
  · rintro ⟨_, k, ok⟩
    exact Code.compare k h (L.refl _) ▸ ok
  · exact fun ok => ⟨_, h, ok⟩

theorem mem_sort : H.mem L r (L.atom (.sort i)) ↔ H.Has L (H.univ i) r := mem_iff (.sort i)

theorem sorted : H.mem L r (L.atom (.sort i)) ↔ ∃ A, H.level i A ∧ H.Code L r A := by
  rw [mem_sort]
  exact ⟨fun ⟨_, h⟩ => ⟨_, real_univ.mp h⟩, fun ⟨_, h⟩ => ⟨_, real_univ.mpr h⟩⟩

/-- Both halves of the product law, for arbitrary actual families and
arbitrary levels. The represented product uses one fixed neutral head. -/
theorem product_law (dom : H.mem L a (L.atom (.sort i)))
    (fam : ∀ r, H.mem L r a → H.mem L (L.app b r) (L.atom (.sort j))) :
    H.mem L (product L a b) (L.atom (.sort (if j = 0 then 0 else max i j))) ∧
    ∀ f, H.mem L f (product L a b) ↔ ∀ r, H.mem L r a → H.mem L (L.app f r) (L.app b r) := by
  obtain ⟨A, levelA, codeA⟩ := sorted.mp dom
  have all (x r) (hr : H.Real L A r x) : H.Has L (H.univ j) (L.app b r) :=
    mem_sort.mp (fam r ((mem_iff codeA).mpr ⟨x, hr⟩))
  obtain ⟨B, values⟩ := induce (B := fun _ => H.univ j) levelA all
  have atProbe (x) (hx : H.elems A x) := real_univ.mp (values x _ (real_probe L levelA x hx))
  have levelB (x) (hx : H.elems A x) := (atProbe x hx).1
  have code : H.Code L (product L a b) (H.pi A B) :=
    .product codeA fun x hx => (atProbe x hx).2
  refine ⟨sorted.mpr ⟨_, level_pi levelA levelB, code⟩, ?_⟩
  intro f
  rw [mem_iff code, (fits levelA levelB).has_pi]
  constructor
  · intro h r hr
    obtain ⟨x, hx⟩ := (mem_iff codeA).mp hr
    exact (mem_iff (real_univ.mp (values x r hx)).2).mpr (h x r hx)
  · intro h x r hx
    exact (mem_iff (real_univ.mp (values x r hx)).2).mp (h r ((mem_iff codeA).mpr ⟨_, hx⟩))

end FormLang.Stage2.TermKernel.Sizes
