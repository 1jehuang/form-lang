import FormLang.Stage2.TermUniverseSemantic

/-!
# Extensionality and inversion of semantic codes

A family is bounded at a *common* level. Nothing about its outputs off
the abstract domain follows from this. The table, arrow and normalized
product equalities are correspondingly only sensitive to that domain.
-/
namespace FormLang.Stage2.TermKernel.Sizes

universe u
variable {V : Type u} (H : Sizes V)

def Fits (a : V) (b : V → V) : Prop :=
  ∃ n, H.level n a ∧ ∀ x, H.elems a x → H.level n (b x)

variable {H} {a c v w x : V} {b d f : V → V} {i j : Nat}

theorem fits (dom : H.level i a) (fam : ∀ x, H.elems a x → H.level j (b x)) : H.Fits a b :=
  ⟨max i j, level_raise dom (Nat.le_max_left ..), fun x hx => level_raise (fam x hx) (Nat.le_max_right ..)⟩

theorem arrow_congr (eq : ∀ x, H.elems a x → b x = d x) : H.arrow a b = H.arrow a d := by
  have e : H.maps a b = H.maps a d := by
    funext z
    apply propext
    exact ⟨fun ⟨f, h, r⟩ => ⟨f, fun x hx => eq x hx ▸ h x hx, r⟩,
      fun ⟨f, h, r⟩ => ⟨f, fun x hx => (eq x hx).symm ▸ h x hx, r⟩⟩
  rw [arrow, arrow, H.table_congr eq, e]

theorem pi_congr (eq : ∀ x, H.elems a x → b x = d x) : H.pi a b = H.pi a d := by
  have ok : (∀ x, H.elems a x → b x = H.unit) ↔ (∀ x, H.elems a x → d x = H.unit) :=
    ⟨fun h x hx => (eq x hx).symm.trans (h x hx), fun h x hx => (eq x hx).trans (h x hx)⟩
  have bad : (∃ x, H.elems a x ∧ b x = H.void) ↔ (∃ x, H.elems a x ∧ d x = H.void) :=
    ⟨fun ⟨x, hx, h⟩ => ⟨x, hx, (eq x hx).symm.trans h⟩,
      fun ⟨x, hx, h⟩ => ⟨x, hx, (eq x hx).trans h⟩⟩
  unfold pi
  split
  · rename_i h
    rw [ite_eq_left (ok.mp h)]
  · rename_i h
    rw [ite_eq_right (mt ok.mpr h)]
    split
    · rename_i e
      rw [ite_eq_left (bad.mp e)]
    · rename_i e
      rw [ite_eq_right (mt bad.mpr e), arrow_congr eq]

theorem Fits.elems_arrow (h : H.Fits a b) : H.elems (H.arrow a b) = H.maps a b := by
  obtain ⟨_, dom, fam⟩ := h
  exact elems_object (small_maps (level_bounded dom).2 fun x hx => (level_bounded (fam x hx)).2)

theorem Fits.get (h : H.Fits a b) (hf : ∀ x, H.elems a x → H.elems (b x) (f x))
    (hx : H.elems a x) : H.get (H.table (H.elems a) f) x = f x := by
  obtain ⟨_, dom, fam⟩ := h
  exact get_table (level_bounded dom).2
    (fun y hy => H.small_low (level_bounded (fam y hy)).2 (hf y hy)) hx

theorem Fits.at_get (h : H.Fits a b) (hv : H.maps a b v) (hx : H.elems a x) :
    H.elems (b x) (H.get v x) := by
  obtain ⟨_, typed, rfl⟩ := hv
  rw [h.get typed hx]
  exact typed x hx

theorem Fits.ext (h : H.Fits a b) (hv : H.maps a b v) (hw : H.maps a b w)
    (eq : ∀ x, H.elems a x → H.get v x = H.get w x) : v = w := by
  obtain ⟨_, f, rfl⟩ := hv
  obtain ⟨_, g, rfl⟩ := hw
  exact H.table_congr fun x hx => (h.get f hx).symm.trans ((eq x hx).trans (h.get g hx))

theorem Fits.proj (h : H.Fits a b) (hx : H.elems a x) : H.get (H.table (H.elems a) b) x = b x := by
  obtain ⟨_, dom, fam⟩ := h
  exact get_table (level_bounded dom).2 (fun y hy => (level_bounded (fam y hy)).1) hx

theorem arrow_dom (e : H.arrow a b = H.arrow c d) : a = c := (H.pair_inj (H.pair_inj e).1).1

theorem Fits.arrow_inj (h : H.Fits a b) (k : H.Fits a d)
    (e : H.arrow a b = H.arrow a d) (hx : H.elems a x) : b x = d x := by
  have eq := (H.pair_inj (H.pair_inj e).1).2
  rw [← h.proj hx, eq, k.proj hx]

theorem univ_inj (e : H.univ i = H.univ j) : i = j := Nat.add_right_cancel (H.tag_inj (H.pair_inj e).1)

theorem univ_ne_unit : H.univ i ≠ H.unit := by
  intro e
  have := H.tag_inj (H.pair_inj e).1
  omega

theorem univ_ne_void : H.univ i ≠ H.void := by
  intro e
  have := H.tag_inj (H.pair_inj e).1
  omega

theorem arrow_ne_unit : H.arrow a b ≠ H.unit := fun e => H.pair_ne_tag _ _ _ (H.pair_inj e).1

theorem arrow_ne_void : H.arrow a b ≠ H.void := fun e => H.pair_ne_tag _ _ _ (H.pair_inj e).1

theorem arrow_ne_univ : H.arrow a b ≠ H.univ i := fun e => H.pair_ne_tag _ _ _ (H.pair_inj e).1

end FormLang.Stage2.TermKernel.Sizes
