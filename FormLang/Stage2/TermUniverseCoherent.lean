import FormLang.Stage2.TermUniverseNames

/-!
# Coherence of the joint finite presentation graph

The two sorts of probes have disjoint input shapes. Comparisons of
products use actual family applications at identical probes. When a
selector lies below a join, a finite shield, not primality of the whole
selector, identifies an upper observation of its active branch.
-/
namespace FormLang.Stage2.TermKernel.TermAlgebra.Ordered.Tables.Dependent

open OrderedAlgebra Palette

variable {x y : D} {X Y : Form} {v : Bool}

namespace Small

private theorem above_bit (h : Small x X) (le : bit v ≤ x) : X = scalar (v = true) := by
  induction h with
  | atom => cases bit_near (.inl le); rfl
  | prop => exact False.elim (bit_not_sort (n := 0) (.inl le))
  | void | pi | over => exact False.elim (bit_not_pair (.inl le))
  | branch =>
    have lt : 2 < v.toNat := selected_high (le (t := .atom v.toNat) rfl)
    exact False.elim (Nat.lt_asymm lt (bit_low v))
  | join _ _ ih ik => exact (tag_prime le).elim ih ik

private theorem above_prop (h : Small x X) (le : U 0 ≤ x) : X = some Test.prop := by
  induction h with
  | atom => exact False.elim (bit_not_sort (n := 0) (.inr le))
  | prop => rfl
  | void | pi | over => exact False.elim (pair_not_sort (n := 0) (.inr le))
  | branch => exact False.elim (selected_even (le (t := .atom 3) rfl) 0 rfl)
  | join _ _ ih ik => exact (tag_prime le).elim ih ik

private inductive Root : D → D → Form → Prop where
  | void {a b} : Small a none → Root a b (some Test.full)
  | pi {a b} {T : Test} {B : T.V → Form} : Small a (some T) →
      (∀ i, Small (app b (T.probe i)) (B i)) → Root a b (formPi T B)
  | over {b} {Q : D → Prop} : (∀ z, Named z → Small (app b z) (scalar (Q z))) →
      Root (U 1) b (scalar (∀ z, Named z → Q z))

private theorem above_pair {a b : D} (h : Small x X) (le : pair a b ≤ x) :
    ∃ c d, Root c d X ∧ a ≤ c ∧ b ≤ d := by
  induction h with
  | atom => exact False.elim (bit_not_pair (.inr le))
  | prop => exact False.elim (pair_not_sort (n := 0) (.inl le))
  | void dom => exact ⟨_, _, .void dom, pair_le le⟩
  | pi dom fam => exact ⟨_, _, .pi dom fam, pair_le le⟩
  | over fam => exact ⟨_, _, .over fam, pair_le le⟩
  | branch =>
    obtain ⟨t, ht⟩ := pair_hit a b
    exact False.elim (Nat.ne_of_gt (selected_high (le ht)) (pair_color ht))
  | join _ _ ih ik => exact (pair_prime le).elim ih ik

/-- Even the **presentation**, not just its ultimate extension, is
uniquely determined along an inclusion of observations. -/
theorem compare (h : Small x X) (k : Small y Y) (le : x ≤ y) : X = Y := by
  induction h generalizing y Y with
  | atom => exact (k.above_bit le).symm
  | prop => exact (k.above_prop le).symm
  | void dom ih =>
    obtain ⟨_, _, root, args, _⟩ := k.above_pair le
    cases root with
    | void => rfl
    | pi dom' => cases ih dom' args
    | over => exact False.elim (dom.not_high (.inl args))
  | @pi _ _ T B dom _ ih ik =>
    obtain ⟨_, _, root, args, funs⟩ := k.above_pair le
    cases root with
    | void dom' => cases ih dom' args
    | @pi _ _ S C dom' fam' =>
      cases Option.some.inj (ih dom' args)
      exact congrArg (formPi T) (funext fun i => ik i (fam' i) (mono_left funs _))
    | over => exact False.elim (dom.not_high (.inl args))
  | @over _ Q _ ih =>
    obtain ⟨_, _, root, args, funs⟩ := k.above_pair le
    cases root with
    | void dom | pi dom => exact False.elim (dom.not_high (.inr args))
    | over fam =>
      apply congrArg scalar
      exact propext ⟨fun all z hz => (scalar_inj (ih z hz (fam z hz) (mono_left funs z))).mp (all z hz),
        fun all z hz => (scalar_inj (ih z hz (fam z hz) (mono_left funs z))).mpr (all z hz)⟩
  | @branch p v _ _ _ _ ih ik =>
    obtain ⟨_, upper, bound⟩ := k.shield (p := p) (v := v)
      (fun other le => Bool.eq_iff_iff.mpr (Iff.of_eq (scalar_inj (ih other le))))
    exact ik upper (bound.project le)
  | join _ _ ih _ => exact ih k (le_trans (into_union_left _ _) le)

theorem agree (h : Small x X) (k : Small y Y) (rel : Near x y) : X = Y :=
  rel.elim (h.compare k) (fun le => (k.compare h le).symm)

end Small

/-- Truth is a special case of small observation. -/
def Truth (x : D) (P : Prop) := Small x (scalar P)

theorem flexible : Flexible Truth where
  atom := .atom
  arrow := by
    intro a b P Q hp hq
    unfold Truth implies at *
    by_cases pos : P
    · rw [scalar_yes pos] at hp
      have eq : (P → Q) = (∀ _ : Test.full.V, Q) :=
        propext ⟨fun h _ => h pos, fun h _ => h ()⟩
      rw [eq, ← formPi_scalar]
      exact .pi hp fun _ => by rw [appK]; exact hq
    · rw [scalar_no pos] at hp
      rw [scalar_yes (show P → Q from fun t => False.elim (pos t))]
      exact .void hp
  agree := fun h k rel => scalar_inj (Small.agree h k rel)
  union := .join
  choose := .branch

theorem Small.correct (h : Small x X) : Correct Truth X := by
  induction h with
  | atom | over => exact correct_scalar flexible
  | prop => exact Test.prop_sound flexible
  | void => exact Test.full_sound flexible
  | pi _ _ ih ik => exact correct_pi flexible ih ik
  | branch _ _ _ ih | join _ _ ih _ => exact ih

end FormLang.Stage2.TermKernel.TermAlgebra.Ordered.Tables.Dependent
