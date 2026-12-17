import FormLang.Stage2.TermUniverseSpaces

/-!
# Every abstract argument has a canonical realizer

The observation rules only use canonical probes. The interpretation
quantifies over arbitrary arguments. Their link is a simultaneous proof
of soundness of observation, closure under joins at a fixed value, and
realization by every neutral trace ending at that value. In particular
an actual argument and its probe have a *typed* common upper bound.
-/
namespace FormLang.Stage2.TermKernel.Sizes

universe u
variable {V R : Type u} [LE R] (H : Sizes V) (L : NeutralOrder R (Label V))

structure Laws (A : V) (P : Rel R V) : Prop where
  value : ∀ {r v}, P r v → H.elems A v
  read : ∀ {r v}, P r v → H.Read L A r v
  trace : ∀ {T z xs v}, H.elems A v → H.Trace L T z xs A v → P (spine L T z xs) v
  join : ∀ {r s v}, P r v → P s v → P (L.join r s) v

variable {H L} {A v w : V} {B : V → V} {P : Rel R V} {Q : V → Rel R V} {r s : R} {i : Nat}

theorem Laws.probe (ok : H.Laws L A P) (h : H.elems A v) : P (Sizes.probe L A v) v :=
  ok.trace h (.start A v)

theorem Laws.arrow (fit : H.Fits A B) (dom : H.Laws L A P)
    (fam : ∀ x, H.elems A x → H.Laws L (B x) (Q x)) :
    H.Laws L (H.arrow A B) (H.sections L A B P Q) where
  value := fun h => fit.elems_arrow.symm ▸ h.1
  read := fun h => .function fit h.1 (fun x hx => (fam x hx).read (h.2 x hx _ (dom.probe hx)))
  trace := by
    intro T z xs v hv trace
    rw [fit.elems_arrow] at hv
    refine ⟨hv, ?_⟩
    intro x hx r hr
    have next := Observe.apply fit hx trace (dom.read hr)
    have ok := (fam x hx).trace (fit.at_get hv hx) next
    rw [spine, List.foldl_append] at ok
    exact ok
  join := by
    intro r s v h k
    refine ⟨h.1, ?_⟩
    intro x hx z hz
    rw [L.app_join]
    exact (fam x hx).join (h.2 x hx z hz) (k.2 x hx z hz)

theorem Space.laws (h : H.Space L A P) : H.Laws L A P := by
  induction h with
  | void =>
    constructor
    · exact fun h => False.elim h
    · exact fun h => False.elim h
    · intro _ _ _ _ hv
      rw [elems_void] at hv
      exact False.elim hv
    · exact fun h => False.elim h
  | unit =>
    constructor
    · intro _ _ hv; rw [elems_unit]; exact hv
    · rintro r _ rfl; exact .full r
    · intro _ _ _ _ hv _; rw [elems_unit] at hv; exact hv
    · exact fun h _ => h
  | sort n =>
    constructor
    · intro _ _ h; rw [elems_univ]; exact h.1
    · exact fun h => .ranked h.1 h.2
    · intro _ _ _ _ hv t
      rw [elems_univ] at hv
      exact ⟨hv, .neutral t⟩
    · exact fun h k => ⟨h.1, .join h.2 k.2⟩
  | arrow fit _ _ ih ik => exact Laws.arrow fit ih ik

namespace Real

theorem value (h : H.Real L A r v) : H.elems A v := by
  obtain ⟨_, cert, hv⟩ := h
  exact cert.laws.value hv

theorem read (h : H.Real L A r v) : H.Read L A r v := by
  obtain ⟨_, cert, hv⟩ := h
  exact cert.laws.read hv

theorem compare (h : H.Real L A r v) (k : H.Real L A s w) (le : r ≤ s) : v = w :=
  Read.compare h.read k.read le

theorem join (h : H.Real L A r v) (k : H.Real L A s v) : H.Real L A (L.join r s) v := by
  obtain ⟨_, cert, hv⟩ := h
  exact cert.iff.mpr (cert.laws.join hv (cert.iff.mp k))

end Real

theorem real_probe (L : NeutralOrder R (Label V)) (h : H.level i A) (v : V) (hv : H.elems A v) :
    H.Real L A (probe L A v) v := (space L h).laws.probe hv

/-- Uniformity of an arbitrary interpretation on the entire class of a
semantic value. No assumption on untyped arguments is used. -/
theorem transfer {Z : Sort _} {F : R → Z} (dom : H.level i A)
    (agree : ∀ {r s v}, H.Real L A r v → H.Real L A s v → r ≤ s → F r = F s)
    (h : H.Real L A r v) : F r = F (probe L A v) := by
  have p := real_probe L dom v h.value
  have u := h.join p
  exact (agree h u (L.le_join_left _ _)).trans (agree p u (L.le_join_right _ _)).symm

end FormLang.Stage2.TermKernel.Sizes
