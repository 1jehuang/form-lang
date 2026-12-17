import FormLang.Stage2.TermUniverseDependentMap

/-!
# Empty and unrestricted fibers of finite presentations

`none` means no realizers and `some full` means all realizers. A product
with any empty fiber is empty, whereas a product of unrestricted fibers
is unrestricted. The other products keep their *dependent* tables. None
of these tests inspects an arbitrary realizer's proposition semantics.
-/
namespace FormLang.Stage2.TermKernel.TermAlgebra.Ordered.Tables.Dependent

open Test

abbrev Form := Option Test

noncomputable def scalar (P : Prop) : Form := by
  classical
  exact if P then some full else none

def denote (L : Scalars) : Form → D → Prop
  | none => fun _ => False
  | some t => t.has L

def Correct (L : Scalars) : Form → Prop
  | none => True
  | some t => t.Sound L

variable {A : Test} {B : A.V → Form} {L : Scalars} {P Q : Prop} {x : D}

theorem scalar_yes (hp : P) : scalar P = some full := by simp [scalar, hp]

theorem scalar_no (hp : ¬ P) : scalar P = none := by simp [scalar, hp]

theorem full_iff : denote L (some full) x ↔ True := ⟨fun _ => trivial, fun _ => ⟨(), trivial⟩⟩

theorem scalar_iff : denote L (scalar P) x ↔ P := by
  by_cases h : P
  · rw [scalar_yes h]
    exact ⟨fun _ => h, fun _ => full_iff.mpr trivial⟩
  · rw [scalar_no h]
    exact ⟨False.elim, h⟩

theorem scalar_inj (e : scalar P = scalar Q) : P = Q := by
  have eq := congrArg (fun t => denote (fun _ _ => False) t K) e
  exact propext (scalar_iff.symm.trans ((Iff.of_eq eq).trans scalar_iff))

theorem correct_scalar (h : Flexible L) : Correct L (scalar P) := by
  by_cases hp : P
  · rw [scalar_yes hp]; exact full_sound h
  · rw [scalar_no hp]; trivial

/-- True fibers are collapsed only when *every* fiber is unrestricted.
No choice of a proof at any particular input is made. -/
noncomputable def formPi (A : Test) (B : A.V → Form) : Form := by
  classical
  exact if ∀ i, B i = some full then some full
    else if ∀ i, (B i).isSome = true then some (A.pi (fun i => (B i).getD full)) else none

theorem formPi_full (h : ∀ i, B i = some full) : formPi A B = some full := by
  simp [formPi, h]

theorem formPi_empty {i : A.V} (h : B i = none) : formPi A B = none := by
  have miss : ¬ ∀ i, (B i).isSome = true := fun all => by have := all i; simp [h] at this
  have notfull : ¬ ∀ i, B i = some full := fun all => by have := all i; simp [h] at this
  simp [formPi, notfull, miss]

theorem formPi_scalar (A : Test) (q : A.V → Prop) :
    formPi A (fun i => scalar (q i)) = scalar (∀ i, q i) := by
  by_cases all : ∀ i, q i
  · rw [scalar_yes all]
    exact formPi_full fun i => scalar_yes (all i)
  · rw [scalar_no all]
    obtain ⟨i, no⟩ := Classical.not_forall.mp all
    exact formPi_empty (i := i) (scalar_no no)

private theorem all_present (h : ¬ ∃ i, B i = none) (i) : B i = some ((B i).getD full) := by
  cases e : B i with
  | none => exact False.elim (h ⟨i, e⟩)
  | some => rfl

private theorem nonscalar (present : ¬ ∃ i, B i = none) (notfull : ¬ ∀ i, B i = some full) :
    formPi A B = some (A.pi (fun i => (B i).getD full)) := by
  have hit (i) : (B i).isSome = true := by rw [all_present present i]; rfl
  simp [formPi, notfull, hit]

theorem correct_pi (h : Flexible L) (a : A.Sound L) (b : ∀ i, Correct L (B i)) :
    Correct L (formPi A B) := by
  by_cases all : ∀ i, B i = some full
  · rw [formPi_full all]; exact full_sound h
  by_cases some : ∃ i, B i = none
  · obtain ⟨_, miss⟩ := some
    rw [formPi_empty miss]; trivial
  rw [nonscalar some all]
  exact Sound.pi a (fun i => (all_present some i) ▸ b i) h

/-- This includes the mixed case, with different nonempty table types
at different arguments, and both degenerate cases. -/
theorem formPi_iff (a : A.Sound L) (b : ∀ i, Correct L (B i)) :
    denote L (formPi A B) x ↔ ∀ y i, A.index L y i → denote L (B i) (app x y) := by
  by_cases all : ∀ i, B i = some full
  · rw [formPi_full all]
    exact ⟨fun _ _ i _ => by rw [all i]; exact full_iff.mpr trivial,
      fun _ => full_iff.mpr trivial⟩
  by_cases some : ∃ i, B i = none
  · obtain ⟨i, miss⟩ := some
    rw [formPi_empty miss]
    refine ⟨False.elim, fun all => ?_⟩
    have bad := all _ i (a.probe i)
    rw [miss] at bad
    exact bad
  rw [nonscalar some all]
  have bs (i) : ((B i).getD full).Sound L := (all_present some i) ▸ b i
  have eq (i) : denote L (B i) = ((B i).getD full).has L := by
    exact congrArg (denote L) (all_present some i)
  simp only [eq]
  exact Sound.sections a bs

end FormLang.Stage2.TermKernel.TermAlgebra.Ordered.Tables.Dependent
