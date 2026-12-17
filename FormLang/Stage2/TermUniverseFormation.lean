import FormLang.Stage2.TermUniverseGuarded

/-!
# Scalar formation on higher and mixed domains

A total scalar family now works over **every** sorted domain, including
arbitrarily dependent products. On finite types, no off-domain family
condition is needed. On an infinite window the condition only concerns
its tests, and false universal statements need just one obligatory
counterexample. All results concern the same signed membership.
-/
namespace FormLang.Stage2.TermKernel.TermAlgebra.Ordered.Tables.Guarded

open OrderedAlgebra

variable {a b x y : D} {i : Nat} {p : Window} {s : Simple}

theorem truth_eq (fam : ∀ x, mem (app b x) (instanceD.univ 0)) :
    mem K (app b x) = mem K (app b y) := by
  have q := scalar_of_sorted (fam (unionD x y))
  exact (coherent.agree (scalar_of_sorted (fam x)) q (.inl (mono_right b (into_union_left _ _)))).trans
    (coherent.agree (scalar_of_sorted (fam y)) q (.inl (mono_right b (into_union_right _ _)))).symm

/-- Covers all inhabited and empty domains. The output need not even be
scalar anywhere if the input has no members. -/
theorem total (dom : mem a (instanceD.univ i))
    (fam : mem (bit true) a → ∀ x, mem (app b x) (instanceD.univ 0)) :
    mem (pair a b) (instanceD.univ 0) := by
  obtain ⟨_, obs, iff⟩ := (valid dom).link
  refine scalar_sorted (Signal.imp (Q := mem K (app b K)) obs ?_)
  intro h x
  obtain ⟨_, hx⟩ := iff.mp h
  have all := fam (common_witness hx)
  rw [truth_eq (x := K) (y := x) all]
  exact scalar_of_sorted (all x)

theorem constant (dom : mem a (instanceD.univ i)) (out : mem y (instanceD.univ 0)) :
    mem (pair a (app K y)) (instanceD.univ 0) :=
  total dom fun _ _ => by rw [appK]; exact out

theorem scalar (dom : mem a (instanceD.univ 0))
    (fam : ∀ x, mem x a → mem (app b x) (instanceD.univ 0)) :
    mem (pair a b) (instanceD.univ 0) := by
  have same := scalar_of_sorted dom
  exact total dom fun h x => fam x ((scalar_iff same).mpr ((scalar_iff same).mp h))

theorem matches_iff (sh : Matches a p) (dom : mem a (instanceD.univ i)) :
    mem x a ↔ p.typ x :=
  Iff.of_eq (congrFun ((valid dom).view.reflects.window sh (.inl (le_refl _))) x)

theorem tested (sh : Matches a p)
    (fam : ∀ x, p.tests x → mem (app b x) (instanceD.univ 0))
    (sat : (∀ x, p.must x → mem K (app b x)) → ∀ x, p.tests x → mem K (app b x)) :
    mem (pair a b) (instanceD.univ 0) :=
  scalar_sorted (.quant (Q := fun x => mem K (app b x)) sh
    (fun x hx => scalar_of_sorted (fam x hx)) sat)

theorem finite (sh : Shape a s) (dom : mem a (instanceD.univ i))
    (fam : ∀ x, mem x a → mem (app b x) (instanceD.univ 0)) :
    mem (pair a b) (instanceD.univ 0) :=
  tested (.small sh) (fun x hx => fam x ((matches_iff (.small sh) dom).mpr
    (Window.has (p := .small s) hx))) (fun h => h)

theorem simple_sorted (s : Simple) : mem s.code (instanceD.univ 1) := by
  induction s with
  | prop => exact successor 0
  | arr s t ih ik =>
    exact positive (j := 1) (by decide) ih (b := app K t.code) fun _ _ => by rw [appK]; exact ik

theorem simple (s : Simple)
    (fam : ∀ x, mem x s.code → mem (app b x) (instanceD.univ 0)) :
    mem (pair s.code b) (instanceD.univ 0) := finite s.shape (simple_sorted s) fam

theorem universal (fam : ∀ x, mem x (instanceD.univ 0) → mem (app b x) (instanceD.univ 0)) :
    mem (pair (instanceD.univ 0) b) (instanceD.univ 0) := simple .prop fam

/-- Testing the whole positive shell does not require a second truth
condition. Every product in the shell is comparable through another
product to one specific *typed* product. -/
theorem shell_saturated (n : Nat)
    (fam : ∀ x, Window.possibleCode n x → mem (app b x) (instanceD.univ 0)) :
    (∀ x, (Window.high n).must x → mem K (app b x)) →
      ∀ x, (Window.high n).may x → mem K (app b x) := by
  rintro h _ (rfl | rfl | ⟨a, d, rfl⟩)
  · exact h _ (.inl rfl)
  · exact h _ (.inr (.inl rfl))
  · have obs (x : D) := scalar_of_sorted (fam (pair x d) (.inr (.inr ⟨_, _, rfl⟩)))
    have cmp (x : D) (hx : x ≤ unionD a (bit false)) := coherent.agree (obs x)
      (obs (unionD a (bit false))) (.inl (mono_right b (instanceD.app_mono
        (mono_right pairing hx) (le_refl d))))
    exact (cmp a (into_union_left _ _)).mpr ((cmp _ (into_union_right _ _)).mp
      (h _ (.inr (.inr ⟨d, rfl⟩))))

theorem shell (n : Nat)
    (fam : ∀ x, Window.possibleCode n x → mem (app b x) (instanceD.univ 0)) :
    mem (pair (instanceD.univ (n+1)) b) (instanceD.univ 0) :=
  tested (.high n) fam (shell_saturated n fam)

end FormLang.Stage2.TermKernel.TermAlgebra.Ordered.Tables.Guarded
