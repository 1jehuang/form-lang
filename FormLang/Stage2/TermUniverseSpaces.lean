import FormLang.Stage2.TermUniverseObserveOrder

/-!
# The all-arguments interpretation of a semantic presentation

Unlike the graph of observations, a function in a space must work on
**all** realizers of each argument. The domain predicate used in this
negative position is a parameter of the constructor. Its certificate,
not the predicate, is built inductively. We prove existence and uniqueness
of the certified predicate at every level.
-/
namespace FormLang.Stage2.TermKernel.Sizes

universe u
variable {V R : Type u} [LE R] (H : Sizes V) (L : NeutralOrder R (Label V))

abbrev Rel (R V : Type u) := R → V → Prop

noncomputable def sections (A : V) (B : V → V) (P : Rel R V) (Q : V → Rel R V) : Rel R V :=
  fun f v => H.maps A B v ∧
    ∀ x, H.elems A x → ∀ r, P r x → Q x (L.app f r) (H.get v x)

inductive Space : V → Rel R V → Prop where
  | void : Space H.void (fun _ _ => False)
  | unit : Space H.unit (fun _ v => v = H.tag 0)
  | sort (i : Nat) : Space (H.univ i) (fun r v => H.level i v ∧ H.Code L r v)
  | arrow {A B P Q} : H.Fits A B → Space A P →
      (∀ x, H.elems A x → Space (B x) (Q x)) →
      Space (H.arrow A B) (H.sections L A B P Q)

def Real (A : V) (r : R) (x : V) := ∃ P, H.Space L A P ∧ P r x

variable {H L} {A C x : V} {B : V → V} {P S : Rel R V} {Q : V → Rel R V}
  {r : R} {i : Nat}

theorem Space.agree (h : H.Space L A P) (k : H.Space L C S) (e : A = C) : P = S := by
  induction h generalizing C S with
  | void =>
    cases k with
    | void => rfl
    | unit => exact False.elim (H.void_ne_unit e)
    | sort => exact False.elim (univ_ne_void e.symm)
    | arrow => exact False.elim (arrow_ne_void e.symm)
  | unit =>
    cases k with
    | void => exact False.elim (H.void_ne_unit e.symm)
    | unit => rfl
    | sort => exact False.elim (univ_ne_unit e.symm)
    | arrow => exact False.elim (arrow_ne_unit e.symm)
  | sort =>
    cases k with
    | void => exact False.elim (univ_ne_void e)
    | unit => exact False.elim (univ_ne_unit e)
    | sort => cases univ_inj e; rfl
    | arrow => exact False.elim (arrow_ne_univ e.symm)
  | @arrow A B P Q fit _ _ ih ik =>
    cases k with
    | void => exact False.elim (arrow_ne_void e)
    | unit => exact False.elim (arrow_ne_unit e)
    | sort => exact False.elim (arrow_ne_univ e)
    | @arrow D E S T fit' dom fam =>
      cases arrow_dom e
      cases ih dom rfl
      have eq (x) (hx : H.elems A x) : Q x = T x :=
        ik x hx (fam x hx) (fit.arrow_inj fit' e hx)
      have same : H.maps A B = H.maps A E := by
        rw [← fit.elems_arrow, e, fit'.elems_arrow]
      funext f v
      apply propext
      constructor
      · rintro ⟨val, all⟩
        exact ⟨same ▸ val, fun x hx r hr => eq x hx ▸ all x hx r hr⟩
      · rintro ⟨val, all⟩
        exact ⟨same.symm ▸ val, fun x hx r hr => (eq x hx).symm ▸ all x hx r hr⟩

theorem Space.iff (h : H.Space L A P) : H.Real L A r x ↔ P r x :=
  ⟨fun ⟨_, k, ok⟩ => k.agree h rfl ▸ ok, fun ok => ⟨_, h, ok⟩⟩

theorem Space.real (h : H.Space L A P) : H.Space L A (H.Real L A) := by
  have e : H.Real L A = P := funext fun _ => funext fun _ => propext h.iff
  rw [e]
  exact h

theorem space_pi (fit : H.Fits A B) (dom : H.Space L A (H.Real L A))
    (fam : ∀ x, H.elems A x → H.Space L (B x) (H.Real L (B x))) :
    H.Space L (H.pi A B) (H.Real L (H.pi A B)) := by
  unfold pi
  split
  · exact Space.real .unit
  split
  · exact Space.real .void
  · exact Space.real (.arrow (Q := fun x => H.Real L (B x)) fit dom fam)

private theorem layer_level {n : Nat} {a : V} (h : H.Layer n (H.level n) a) :
    H.level (n+1) a := h

theorem space (L : NeutralOrder R (Label V)) (h : H.level i A) : H.Space L A (H.Real L A) := by
  induction i generalizing A with
  | zero =>
    rcases h with rfl | rfl
    · exact Space.real .void
    · exact Space.real .unit
  | succ n ih =>
    change H.Layer n (H.level n) A at h
    induction h with
    | prior h => exact ih h
    | sort => exact Space.real (.sort n)
    | pi dom fam l r =>
      exact space_pi (fits (layer_level dom) (fun x hx => layer_level (fam x hx))) l r

theorem real_unit : H.Real L H.unit r x ↔ x = H.tag 0 := Space.iff .unit

theorem no_void : ¬ H.Real L H.void r x := (Space.iff .void).mp

theorem real_univ : H.Real L (H.univ i) r x ↔ H.level i x ∧ H.Code L r x := Space.iff (.sort i)

theorem Fits.real_arrow (fit : H.Fits A B) : H.Real L (H.arrow A B) r x ↔
    H.maps A B x ∧ ∀ y, H.elems A y → ∀ z, H.Real L A z y → H.Real L (B y) (L.app r z) (H.get x y) := by
  obtain ⟨_, dom, fam⟩ := fit
  exact Space.iff (.arrow (Q := fun y => H.Real L (B y)) (fits dom fam)
    (space L dom) (fun y hy => space L (fam y hy)))

end FormLang.Stage2.TermKernel.Sizes
