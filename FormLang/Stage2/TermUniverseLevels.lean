import FormLang.Stage2.TermUniverseReflect

/-!
# Universe, section and small-domain laws for the dependent graph

The auxiliary level zero now sits at `U 1`, not `U 0`. At the actual
`U 0`, truth values are unrestricted or empty extensions of small codes.
All products have exact uniform membership and all positive formation
levels work. Zero formation below is for all small domains and `U 1`
itself. No claim about scalar formation at arbitrary higher domains is
assumed or made.
-/
namespace FormLang.Stage2.TermKernel.TermAlgebra.Ordered.Tables.Dependent

open SeparatedAlgebra

variable {a b f x : D} {i j : Nat} {t : Form} {P : Prop}

def mem (x a : D) : Prop := large.realizes graph x a

theorem Small.mem_iff (h : Small a t) : mem x a ↔ denote Truth t x :=
  realizes_iff separated (.ground ⟨_, h, rfl⟩)

theorem Truth.mem_iff (h : Truth a P) : mem x a ↔ P :=
  (Small.mem_iff h).trans scalar_iff

theorem mem_zero : mem a (U 0) ↔ ∃ v : Bool, Truth a (v = true) := Small.prop.mem_iff

theorem truth_sorted (h : Truth a P) : mem a (U 0) := by
  by_cases hp : P
  · have e : P = (true = true) := propext ⟨fun _ => rfl, fun _ => hp⟩
    exact mem_zero.mpr ⟨true, e ▸ h⟩
  · have e : P = (false = true) := propext ⟨fun p => False.elim (hp p), fun e => nomatch e⟩
    exact mem_zero.mpr ⟨false, e ▸ h⟩

theorem sorted_truth (h : mem a (U 0)) : Truth a (mem K a) := by
  obtain ⟨_, obs⟩ := mem_zero.mp h
  rw [propext (Truth.mem_iff obs)]
  exact obs

theorem mem_one : mem a (U 1) ↔ Codes a := by
  change large.realizes graph a (large.univ 0) ↔ _
  rw [realizes_sort separated, first_level]

theorem zero_one (h : mem a (U 0)) : mem a (U 1) :=
  mem_one.mpr ⟨_, sorted_truth h⟩

theorem successor (i : Nat) : mem (U i) (U (i+1)) := by
  cases i with
  | zero => exact mem_one.mpr ⟨_, .prop⟩
  | succ i => exact SeparatedAlgebra.successor large graph i

theorem bit_sorted (v : Bool) : mem (bit v) (U 0) := mem_zero.mpr ⟨_, .atom v⟩

theorem empty (x : D) : ¬ mem x (bit false) := fun hx =>
  Bool.false_ne_true ((Truth.mem_iff (Small.atom false)).mp hx)

theorem full (x : D) : mem x (bit true) := (Truth.mem_iff (Small.atom true)).mpr rfl

private theorem into_tower (h : mem a (U i)) : large.realizes graph a (large.univ i.pred) := by
  cases i with
  | zero => exact zero_one h
  | succ => exact h

/-- One and the same section must realize every actual fiber. This uses
no off-domain restriction on `b`, even for impredicative targets. -/
theorem product_iff (dom : mem a (U i)) (fam : ∀ x, mem x a → mem (app b x) (U j)) :
    mem f (pair a b) ↔ ∀ x, mem x a → mem (app f x) (app b x) :=
  factors.realizes_product separated (into_tower dom) (fun x hx => into_tower (fam x hx))

theorem small_product (dom : Codes a) (fam : ∀ x, mem x a → Codes (app b x)) :
    Codes (pair a b) := by
  obtain ⟨_ | A, h⟩ := dom
  · exact ⟨_, .void h⟩
  have ok : A.Sound Truth := h.correct
  have test (i : A.V) := fam _ (h.mem_iff.mpr ⟨i, ok.probe i⟩)
  exact ⟨_, .pi (B := fun i => Classical.choose (test i)) h fun i => Classical.choose_spec (test i)⟩

/-- All positive targets, including the boundary (`max i j = 1`) that
cannot be discharged by closure of the higher levels. -/
theorem positive (pos : j ≠ 0) (dom : mem a (U i))
    (fam : ∀ x, mem x a → mem (app b x) (U j)) : mem (pair a b) (U (max i j)) := by
  cases e : max i j with
  | zero => omega
  | succ n =>
    cases n with
    | zero =>
      cases (show j = 1 by omega)
      have small : mem a (U 1) := by
        cases i with
        | zero => exact zero_one dom
        | succ i => cases (show i = 0 by omega); exact dom
      exact mem_one.mpr (small_product (mem_one.mp small) (fun x hx => mem_one.mp (fam x hx)))
    | succ n =>
      change large.realizes graph _ (large.univ (n+1))
      rw [realizes_sort separated]
      exact ⟨_, factors.realize_sections separated (by rw [Nat.pred_eq_sub_one]; omega : i.pred ≤ n+1)
        (by rw [Nat.pred_eq_sub_one]; omega : j.pred ≤ n+1)
        (into_tower dom) (fun x hx => into_tower (fam x hx))⟩

/-- Any small domain, including arbitrary dependent finite presentations,
not just scalar domains. -/
theorem small_zero (dom : Codes a) (fam : ∀ x, mem x a → mem (app b x) (U 0)) :
    mem (pair a b) (U 0) := by
  obtain ⟨_ | A, h⟩ := dom
  · apply truth_sorted (P := True)
    unfold Truth
    rw [scalar_yes trivial]
    exact .void h
  have ok : A.Sound Truth := h.correct
  apply truth_sorted (P := ∀ i, mem K (app b (A.probe i)))
  unfold Truth
  rw [← formPi_scalar]
  exact .pi h fun i => sorted_truth (fam _ (h.mem_iff.mpr ⟨i, ok.probe i⟩))

/-- The entire first positive universe can be the domain, including codes
of propositions whose own quantifiers run over this same universe. -/
theorem first_zero (fam : ∀ x, mem x (U 1) → mem (app b x) (U 0)) :
    mem (pair (U 1) b) (U 0) :=
  truth_sorted (P := ∀ x, Named x → mem K (app b x))
    (.over (fun x hx => sorted_truth (fam x (mem_one.mpr hx.codes))))

end FormLang.Stage2.TermKernel.TermAlgebra.Ordered.Tables.Dependent
