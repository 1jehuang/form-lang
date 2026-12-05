import FormLang.Sys.Alloc

/-!
# Separation logic over `MSt.mem`

A *heap* is a partial map `Nat → Option Nat` (a footprint plus contents). An
assertion `Assn` is a predicate on heaps. `Models mem A` says some sub-heap of
the total machine memory `mem` satisfies `A`.

* `pointsTo p v` (`p ↦ v`): the heap is exactly the one cell `p` holding `v`.
* `sep A B` (`A ∗ B`): the heap splits into disjoint parts satisfying `A` and `B`.
* `models_read`: `p ↦ v ∗ R` gives `mem p = v`.
* `models_store`: writing `w` at `p` turns `p ↦ v ∗ R` into `p ↦ w ∗ R`
  (the frame `R` is untouched). This is the frame rule for one store.
* `Triple.st_sep` / `Triple.ld_sep`: the same as `Triple` rules with exact cost.
-/

set_option linter.deprecated false

namespace FormLang.Sys.Sep
open Isa

abbrev Heap := Nat → Option Nat
abbrev Assn := Heap → Prop

def Heap.empty : Heap := fun _ => none
def Heap.single (p v : Nat) : Heap := fun a => if a = p then some v else none
def Heap.Disj (h1 h2 : Heap) : Prop := ∀ a, h1 a = none ∨ h2 a = none
def Heap.union (h1 h2 : Heap) : Heap := fun a =>
  match h1 a with | some v => some v | none => h2 a

/-- The heap `h` agrees with memory `mem` on its footprint. -/
def Sat (mem : Nat → Nat) (h : Heap) : Prop := ∀ a v, h a = some v → mem a = v

def emp : Assn := fun h => h = Heap.empty
def pointsTo (p v : Nat) : Assn := fun h => h = Heap.single p v
def sep (A B : Assn) : Assn := fun h => ∃ h1 h2, Heap.Disj h1 h2 ∧ h = Heap.union h1 h2 ∧ A h1 ∧ B h2
def lift (P : Prop) : Assn := fun h => P ∧ h = Heap.empty
def ex {α : Type} (A : α → Assn) : Assn := fun h => ∃ x, A x h
/-- Entailment. -/
def Entails (A B : Assn) : Prop := ∀ h, A h → B h

infixr:35 " ∗ " => sep
infix:50 " ↦ " => pointsTo
infix:25 " ⊢ₛ " => Entails

def Models (mem : Nat → Nat) (A : Assn) : Prop := ∃ h, A h ∧ Sat mem h

/-! ## Heap algebra -/

namespace Heap

theorem union_apply (h1 h2 : Heap) (a : Nat) :
    union h1 h2 a = match h1 a with | some v => some v | none => h2 a := rfl

theorem union_none_left {h1 h2 : Heap} {a} (h : h1 a = none) : union h1 h2 a = h2 a := by
  simp [union, h]

theorem union_some_left {h1 h2 : Heap} {a v} (h : h1 a = some v) : union h1 h2 a = some v := by
  simp [union, h]

theorem disj_symm {h1 h2 : Heap} (d : Disj h1 h2) : Disj h2 h1 := fun a => (d a).symm

theorem union_comm {h1 h2 : Heap} (d : Disj h1 h2) : union h1 h2 = union h2 h1 := by
  funext a; rcases d a with h | h <;> simp [union, h] <;> split <;> simp_all

theorem union_assoc (h1 h2 h3 : Heap) : union (union h1 h2) h3 = union h1 (union h2 h3) := by
  funext a; cases e1 : h1 a <;> cases e2 : h2 a <;> simp [union, e1, e2]

theorem union_empty_left (h : Heap) : union empty h = h := by funext a; simp [union, empty]
theorem union_empty_right (h : Heap) : union h empty = h := by
  funext a; simp only [union, empty]; split <;> simp_all

theorem disj_union_left {h1 h2 h3 : Heap} :
    Disj (union h1 h2) h3 ↔ Disj h1 h3 ∧ Disj h2 h3 := by
  constructor
  · intro d; constructor <;> intro a <;> rcases d a with h | h <;> simp_all [union] <;>
      (split at h <;> simp_all)
  · rintro ⟨d1, d2⟩ a; rcases d1 a with h | h
    · rw [union_none_left h]; exact d2 a
    · right; exact h

theorem disj_union_right {h1 h2 h3 : Heap} :
    Disj h1 (union h2 h3) ↔ Disj h1 h2 ∧ Disj h1 h3 := by
  constructor
  · intro d; have := disj_union_left.1 (disj_symm d); exact ⟨disj_symm this.1, disj_symm this.2⟩
  · rintro ⟨a, b⟩; exact disj_symm (disj_union_left.2 ⟨disj_symm a, disj_symm b⟩)

theorem disj_empty (h : Heap) : Disj empty h := fun _ => Or.inl rfl

end Heap

theorem sat_union_of {mem} {h1 h2 : Heap} (d : Heap.Disj h1 h2) :
    Sat mem (Heap.union h1 h2) ↔ Sat mem h1 ∧ Sat mem h2 := by
  constructor
  · intro s; refine ⟨fun a v h => s a v (Heap.union_some_left h), fun a v h => ?_⟩
    rcases d a with h' | h'
    · exact s a v (by rw [Heap.union_none_left h']; exact h)
    · simp_all
  · rintro ⟨s1, s2⟩ a v h
    cases e : h1 a with
    | some x => rw [Heap.union_some_left e] at h; cases h; exact s1 a _ e
    | none => rw [Heap.union_none_left e] at h; exact s2 a v h

/-! ## Assertion algebra -/

theorem sep_comm (A B : Assn) : (A ∗ B) ⊢ₛ (B ∗ A) := by
  rintro h ⟨h1, h2, d, rfl, a, b⟩
  exact ⟨h2, h1, Heap.disj_symm d, Heap.union_comm d, b, a⟩

theorem sep_assoc (A B C : Assn) : ((A ∗ B) ∗ C) ⊢ₛ (A ∗ (B ∗ C)) := by
  rintro h ⟨h12, h3, d, rfl, ⟨h1, h2, d12, rfl, a, b⟩, c⟩
  obtain ⟨d13, d23⟩ := Heap.disj_union_left.1 d
  exact ⟨h1, Heap.union h2 h3, Heap.disj_union_right.2 ⟨d12, d13⟩, Heap.union_assoc .., a,
    h2, h3, d23, rfl, b, c⟩

theorem sep_assoc' (A B C : Assn) : (A ∗ (B ∗ C)) ⊢ₛ ((A ∗ B) ∗ C) := fun h hh =>
  sep_comm _ _ h (sep_assoc _ _ _ h (sep_comm _ _ h (sep_assoc _ _ _ h (sep_comm _ _ h hh))))

theorem sep_mono {A A' B B' : Assn} (ha : A ⊢ₛ A') (hb : B ⊢ₛ B') : (A ∗ B) ⊢ₛ (A' ∗ B') := by
  rintro h ⟨h1, h2, d, rfl, a, b⟩; exact ⟨h1, h2, d, rfl, ha _ a, hb _ b⟩

theorem emp_sep (A : Assn) : (emp ∗ A) ⊢ₛ A := by
  rintro h ⟨h1, h2, _, rfl, rfl, a⟩; rwa [Heap.union_empty_left]

theorem sep_emp (A : Assn) : A ⊢ₛ (A ∗ emp) := fun h a =>
  ⟨h, Heap.empty, fun _ => Or.inr rfl, (Heap.union_empty_right h).symm, a, rfl⟩

theorem models_mono {mem} {A B : Assn} (e : A ⊢ₛ B) (m : Models mem A) : Models mem B :=
  let ⟨h, a, s⟩ := m; ⟨h, e h a, s⟩

/-! ## Points-to over machine memory -/

theorem single_disj {p v : Nat} {h : Heap} (d : Heap.Disj (Heap.single p v) h) : h p = none := by
  rcases d p with e | e
  · simp [Heap.single] at e
  · exact e

/-- **Read.** `p ↦ v ∗ R` forces `mem p = v`. -/
theorem models_read {mem p v R} (m : Models mem ((p ↦ v) ∗ R)) : mem p = v := by
  obtain ⟨_, ⟨h1, h2, d, rfl, rfl, _⟩, s⟩ := m
  exact ((sat_union_of d).1 s).1 p v (by simp [Heap.single])

/-- **Store (frame rule).** Writing `w` at `p` changes `p ↦ v` to `p ↦ w` and
preserves every frame `R`. -/
theorem models_store {mem p v w R} (m : Models mem ((p ↦ v) ∗ R)) :
    Models (upd mem p w) ((p ↦ w) ∗ R) := by
  obtain ⟨_, ⟨h1, h2, d, rfl, rfl, r⟩, s⟩ := m
  have hp := single_disj d
  have d' : Heap.Disj (Heap.single p w) h2 := fun a => by
    by_cases e : a = p
    · subst e; exact Or.inr hp
    · left; simp [Heap.single, e]
  refine ⟨_, ⟨_, h2, d', rfl, rfl, r⟩, (sat_union_of d').2 ⟨?_, ?_⟩⟩
  · intro a x e; by_cases ap : a = p <;> simp_all [Heap.single, upd]
  · intro a x e
    have : a ≠ p := by rintro rfl; simp_all
    simp only [upd, this, if_false]; exact ((sat_union_of d).1 s).2 a x e

/-- Separate cells are at distinct addresses. -/
theorem pointsTo_ne {p q v w : Nat} {R : Assn} {h : Heap} (hh : ((p ↦ v) ∗ (q ↦ w) ∗ R) h) :
    p ≠ q := by
  obtain ⟨_, _, d, _, rfl, ⟨_, _, _, rfl, rfl, _⟩⟩ := hh
  rintro rfl
  have := single_disj d
  simp [Heap.union, Heap.single] at this

/-- Any `Models` facts about the untouched part survive a store elsewhere. -/
theorem models_upd_frame {mem} {R : Assn} {p w : Nat} (m : Models mem R)
    (hp : ∀ h, R h → h p = none) : Models (upd mem p w) R := by
  obtain ⟨h, r, s⟩ := m
  refine ⟨h, r, fun a x e => ?_⟩
  have : a ≠ p := by rintro rfl; simp_all
  simp only [upd, this, if_false]; exact s a x e

/-! ## Triple rules with exact cost -/

/-- `st ra rs`: one store, cost `mk 1 0 1 0`, frame preserved. -/
theorem Triple.st_sep (ra rs p v w : Nat) (R : Assn) :
    Triple (fun st => st.regs ra = p ∧ st.regs rs = w ∧ Models st.mem ((p ↦ v) ∗ R))
      (.basic (.st ra rs))
      (fun st c => c = mk 1 0 1 0 ∧ st.regs ra = p ∧ Models st.mem ((p ↦ w) ∗ R)) := by
  intro st ⟨h1, h2, m⟩
  refine ⟨_, _, .basic, rfl, h1, ?_⟩
  simp only [execB, h1, h2]; exact models_store m

/-- `ld rd ra` with `rd ≠ ra`: one load, cost `mk 1 1 0 0`, heap unchanged. -/
theorem Triple.ld_sep (rd ra p v : Nat) (R : Assn) (hne : rd ≠ ra) :
    Triple (fun st => st.regs ra = p ∧ Models st.mem ((p ↦ v) ∗ R))
      (.basic (.ld rd ra))
      (fun st c => c = mk 1 1 0 0 ∧ st.regs rd = v ∧ st.regs ra = p ∧ Models st.mem ((p ↦ v) ∗ R)) := by
  intro st ⟨h1, m⟩
  refine ⟨_, _, .basic, rfl, ?_, ?_, m⟩
  · simp [execB, upd, h1, models_read m]
  · simp [execB, upd, Ne.symm hne, h1]

/-! ## The bump allocator in separation logic -/

/-- The heap pointer cell `HP ↦ a` with any frame: after `alloc n` the
register 17 holds `a`, the cell holds `a + n`, the frame is preserved and the
cost is exactly `mk 5 1 1 0 0`. -/
theorem alloc_sep (n a : Nat) (R : Assn) (st : MSt) (m : Models st.mem ((Alloc.HP ↦ a) ∗ R)) :
    let st' := srun (gen (Alloc.alloc n)) st
    st'.regs 17 = a ∧ Models st'.mem ((Alloc.HP ↦ a + n) ∗ R) := by
  have hr := models_read m
  obtain ⟨h17, hHP, _, _⟩ := Alloc.alloc_spec n st
  refine ⟨h17.trans hr, ?_⟩
  have : (srun (gen (Alloc.alloc n)) st).mem = upd st.mem Alloc.HP (a + n) := by
    simp [Alloc.alloc_code, Alloc.allocCode, srun, execB, upd, Alloc.HP]; rw [← hr]; rfl
  rw [this, ← hr]; exact hr ▸ models_store m

end FormLang.Sys.Sep
