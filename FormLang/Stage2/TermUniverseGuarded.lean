import FormLang.Stage2.TermUniverseSections

/-!
# Signed membership

The positive levels supply actual views, signs and inhabitants. Product
membership follows for *all* sorted families, without any assumption
about scalar formation. The only part of the Model contract that is not
established here is formation into level zero.
-/
namespace FormLang.Stage2.TermKernel.TermAlgebra.Ordered.Tables.Guarded

open OrderedAlgebra SeparatedAlgebra

variable {a b x y f : D} {X Z : D → Prop} {Y : D → D → Prop} {P : Prop} {n i j : Nat}

structure Valid (i : Nat) (a : D) (X : D → Prop) : Prop where
  view : View a X
  link : Link a X
  pos : i ≠ 0 → Signal a .pos ∧ X (bit true)

namespace Valid

private theorem of_pos (view : View a X) (p : Signal a .pos) (top : X (bit true)) : Valid i a X :=
  ⟨view, ⟨_, p, ⟨fun _ => ⟨_, top⟩, fun _ => trivial⟩⟩, fun _ => ⟨p, top⟩⟩

private theorem of_product (dom : Valid i a X) (pos : j ≠ 0)
    (fam : ∀ x, X x → Valid j (app b x) (Y x)) :
    Valid n (pair a b) (instanceD.sections X Y) := by
  refine of_pos (dom.view.product dom.link (fun x hx => (fam x hx).view)) ?_ ?_
  · obtain ⟨_, obs, eq⟩ := dom.link
    refine .pi obs ?_ ?_
    · intro h
      obtain ⟨_, hx⟩ := eq.mp h
      exact ((fam _ (dom.view.pointed hx)).pos pos).1
    · intro c p sh r x hx
      have typed : X x := (congrFun (dom.view.reflects.window sh r) x).mpr (Window.has hx)
      exact ((fam _ typed).pos pos).1
  · intro z hz
    rw [show instanceD.app (bit true) z = bit true from app_tag 1 z]
    exact ((fam z hz).pos pos).2

private theorem stage (le : i ≤ n) (h : tower n i a X) : Valid i a X := by
  induction n generalizing i a X with
  | zero =>
    cases Nat.eq_zero_of_le_zero le
    obtain ⟨P, p, rfl⟩ := h
    exact ⟨.atom p, ⟨_, p, ⟨fun h => ⟨K, h⟩, fun ⟨_, h⟩ => h⟩⟩, fun h => False.elim (h rfl)⟩
  | succ n ih =>
    change Stage n (tower n) i a X at h
    clear le
    induction h with
    | prior prior h => exact ih prior h
    | point =>
      have eq : True = (true = true) := propext ⟨fun _ => rfl, fun _ => trivial⟩
      exact of_pos (.atom (P := True) (eq.symm ▸ Signal.atom true)) .point trivial
    | sort => exact of_pos (.sort n) (.sort n) (point n)
    | pi pos _ _ _ dom fam => exact of_product dom pos fam

theorem of_level (h : atLevel i a X) : Valid i a X := stage (Nat.le_refl i) h

end Valid

def mem (x a : D) : Prop := ∃ X, View a X ∧ X x

theorem mem_iff (h : View a X) : mem x a ↔ X x := by
  constructor
  · rintro ⟨_, k, hx⟩
    exact k.agree h (.inl (le_refl _)) ▸ hx
  · exact fun hx => ⟨_, h, hx⟩

theorem sorted : mem a (instanceD.univ i) ↔ codes i a := mem_iff (.sort i)

theorem at_level (h : mem a (instanceD.univ i)) : atLevel i a (fun x => mem x a) := by
  obtain ⟨X, hx⟩ := sorted.mp h
  have eq : (fun x => mem x a) = X := funext fun _ => propext (mem_iff (Valid.of_level hx).view)
  exact eq.symm ▸ hx

theorem valid (h : mem a (instanceD.univ i)) : Valid i a (fun x => mem x a) :=
  Valid.of_level (at_level h)

theorem successor (n : Nat) : mem (instanceD.univ n) (instanceD.univ (n+1)) :=
  sorted.mpr ⟨_, atLevel_sort⟩

theorem exact_sort : mem (instanceD.univ i) (instanceD.univ j) ↔ j = i+1 := sorted.trans universe_sort

theorem scalar_iff (p : Scalar a P) : mem x a ↔ P := mem_iff (.atom p)

theorem scalar_sorted (p : Scalar a P) : mem a (instanceD.univ 0) := sorted.mpr ⟨_, _, p, rfl⟩

theorem scalar_of_sorted (h : mem a (instanceD.univ 0)) : Scalar a (mem K a) := by
  obtain ⟨_, _, p, _⟩ := sorted.mp h
  exact (propext (scalar_iff p)).symm ▸ p

theorem nontrivial : mem instanceD.bot (instanceD.univ 0) ∧
    mem instanceD.top (instanceD.univ 0) ∧
    (∀ x, ¬ mem x instanceD.bot) ∧ (∀ x, mem x instanceD.top) :=
  ⟨scalar_sorted (.atom false), scalar_sorted (.atom true),
    fun _ p => Bool.false_ne_true ((scalar_iff (.atom false)).mp p),
    fun _ => (scalar_iff (.atom true)).mpr rfl⟩

theorem common_witness (h : mem x a) : mem (bit true) a := by
  obtain ⟨_, k, hx⟩ := h
  exact (mem_iff k).mpr (k.pointed hx)

theorem product (dom : mem a (instanceD.univ i))
    (fam : ∀ x, mem x a → mem (app b x) (instanceD.univ j)) :
    mem f (pair a b) ↔ ∀ x, mem x a → mem (app f x) (app b x) :=
  mem_iff ((valid dom).view.product (Y := fun x y => mem y (app b x)) (valid dom).link
    (fun x hx => (valid (fam x hx)).view))

theorem positive (pos : j ≠ 0) (dom : mem a (instanceD.univ i))
    (fam : ∀ x, mem x a → mem (app b x) (instanceD.univ j)) :
    mem (pair a b) (instanceD.univ (max i j)) :=
  sorted.mpr ⟨_, atLevel_pi (Y := fun x y => mem y (app b x)) pos (at_level dom)
    (fun x hx => at_level (fam x hx))⟩

end FormLang.Stage2.TermKernel.TermAlgebra.Ordered.Tables.Guarded
