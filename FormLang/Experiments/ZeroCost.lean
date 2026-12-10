import FormLang.Experiments.SafeAsm

/-!
# Experiment: bug prevention by construction must be zero cost

A *discipline* is any rule deciding which asm blocks are accepted for a spec
(a type system, a borrow checker, a proof obligation). Two requirements:

* `Sound S`: every accepted block is correct (`SafeMeets`: terminates at the
  block end, meets the postcondition, writes only its footprint).
* `ZeroCost S`: every correct block has an accepted block with exactly the same
  runs, so the same final states and the same cost vectors. Safety never forces
  a slower program.

Results:
* `safeMeets_sound`, `safeMeets_zeroCost`: the single spec judgment is both.
* `sound_le_safeMeets`: every sound discipline accepts only `SafeMeets` blocks,
  so `SafeMeets` is the largest sound discipline.
* `zeroCost_optimal`: under a zero-cost discipline, optimal among accepted
  blocks implies optimal among all correct blocks.
* `checked_not_zeroCost`: a "bounds check before every store" discipline
  (a Rust-like runtime check, stated semantically) is sound but not zero cost.

Not imported by production modules. Build with
`lake env lean FormLang/Experiments/ZeroCost.lean`.
-/

namespace FormLang.Experiments.ZeroCost
open FormLang FormLang.Isa FormLang.Experiments.SafeAsm

structure Spec where
  P : MSt → Prop
  Q : MSt → MSt → Prop
  fp : Nat → Prop

/-- The one semantic correctness property. -/
def Correct (sp : Spec) (D : List Instr) : Prop := SafeMeets sp.P sp.Q sp.fp D

abbrev Discipline := Spec → List Instr → Prop

def Sound (S : Discipline) : Prop := ∀ sp D, S sp D → Correct sp D

/-- Same runs: identical final states and cost vectors from every state. -/
def SameRuns (D D' : List Instr) : Prop := ∀ st st' c, MRun D' st st' c ↔ MRun D st st' c

def ZeroCost (S : Discipline) : Prop :=
  ∀ sp D, Correct sp D → ∃ D', S sp D' ∧ SameRuns D D'

/-! ## The spec judgment is sound, zero cost, and the largest sound discipline -/

theorem safeMeets_sound : Sound Correct := fun _ _ h => h

theorem safeMeets_zeroCost : ZeroCost Correct :=
  fun _ D h => ⟨D, h, fun _ _ _ => Iff.rfl⟩

theorem sound_le_safeMeets {S : Discipline} (h : Sound S) {sp D} (hS : S sp D) :
    Correct sp D := h sp D hS

/-! ## Optimality transfers through a zero-cost discipline -/

/-- `D` costs no more than `E` from every precondition state. -/
def CostLe (sp : Spec) (D E : List Instr) : Prop :=
  ∀ st, sp.P st → ∀ s1 s2 c1 c2, MRun D st s1 c1 → MRun E st s2 c2 → c1 ≤ c2

def OptimalIn (A : List Instr → Prop) (sp : Spec) (D : List Instr) : Prop :=
  A D ∧ ∀ E, A E → CostLe sp D E

theorem zeroCost_optimal {S : Discipline} (hs : Sound S) (hz : ZeroCost S) {sp D}
    (h : OptimalIn (S sp) sp D) : OptimalIn (Correct sp) sp D := by
  refine ⟨hs sp D h.1, fun E hE => ?_⟩
  obtain ⟨E', hE', hsame⟩ := hz sp E hE
  intro st hP s1 s2 c1 c2 h1 h2
  exact h.2 E' hE' st hP s1 s2 c1 c2 h1 ((hsame st s2 c2).2 h2)

/-! ## Counterexample: a bounds-check discipline is sound but not zero cost -/

/-- Every store is paid for by a branch (a bounds check) on every run. -/
def Checked : Discipline := fun sp D =>
  Correct sp D ∧ ∀ st, sp.P st → ∀ st' c, MRun D st st' c → c.get .store ≤ c.get .branch

theorem checked_sound : Sound Checked := fun _ _ h => h.1

/-- One store to address 3; the precondition already guarantees it is in bounds. -/
def one : List Instr := [.basic (.st 0 1)]

def spOne : Spec := ⟨fun st => st.regs 0 = 3, fun _ _ => True, (· = 3)⟩

theorem runOne (st : MSt) : MRun one st (execB (.st 0 1) st) (bcost (.st 0 1)) :=
  Steps.cast (.step (i := .basic (.st 0 1)) rfl rfl .refl) rfl rfl (Cost.add_zero _)

theorem one_end : fetch one (one.length : Int) = none := rfl

theorem one_correct : Correct spOne one := by
  intro st hP
  refine ⟨⟨_, _, runOne st⟩, fun st' c hr => ?_⟩
  obtain ⟨rfl, rfl⟩ := Steps.det one_end hr (runOne st)
  refine ⟨trivial, fun a ha => ?_⟩
  simp only [execB, upd]
  rw [ite_eq_right_iff.mpr (fun h => absurd (show spOne.fp a from h.trans hP) ha)]

theorem checked_not_zeroCost : ¬ ZeroCost Checked := by
  intro hz
  obtain ⟨D', ⟨_, hchk⟩, hsame⟩ := hz spOne one one_correct
  let st : MSt := ⟨fun _ => 3, fun _ => 0⟩
  have hr := (hsame st _ _).2 (runOne st)
  have := hchk st rfl _ _ hr
  exact absurd this (by decide)

end FormLang.Experiments.ZeroCost

#print axioms FormLang.Experiments.ZeroCost.safeMeets_zeroCost
#print axioms FormLang.Experiments.ZeroCost.zeroCost_optimal
#print axioms FormLang.Experiments.ZeroCost.checked_not_zeroCost
