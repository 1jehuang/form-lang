import FormLang.Design

/-!
# Experiment: a single "does nothing bad" judgment for asm blocks

`SafeMeets P Q fp D`: from every state satisfying `P`, `D` has a run that exits
at the block end (`MRun`, so no wild jump or stuck pc), and every such run
satisfies `Q` and leaves memory outside the footprint `fp` unchanged.

Not imported by production modules. Build with
`lake env lean FormLang/Experiments/SafeAsm.lean`.
-/

namespace FormLang.Experiments.SafeAsm
open FormLang FormLang.Isa

/-- Memory outside `fp` is unchanged. -/
def Frame (fp : Nat → Prop) (st st' : MSt) : Prop := ∀ a, ¬ fp a → st'.mem a = st.mem a

def SafeMeets (P : MSt → Prop) (Q : MSt → MSt → Prop) (fp : Nat → Prop)
    (D : List Instr) : Prop :=
  ∀ st, P st → (∃ st' c, MRun D st st' c) ∧
    ∀ st' c, MRun D st st' c → Q st st' ∧ Frame fp st st'

/-- (1) Soundness: exit at block end, postcondition, no write outside `fp`. -/
theorem safe_sound {P Q fp D} (h : SafeMeets P Q fp D) {st} (hP : P st) :
    (∃ st' c, Steps D 0 st D.length st' c) ∧
    ∀ st' c, Steps D 0 st D.length st' c → Q st st' ∧ ∀ a, ¬ fp a → st'.mem a = st.mem a :=
  h st hP

/-- (2) Completeness: any correct, footprint-respecting block is `SafeMeets`
as is, with the same instructions (hence the same runs and costs). -/
theorem safe_complete {P Q fp} {D : List Instr}
    (hrun : ∀ st, P st → ∃ st' c, MRun D st st' c)
    (hQ : ∀ st st' c, P st → MRun D st st' c → Q st st')
    (hfp : ∀ st st' c, P st → MRun D st st' c → Frame fp st st') :
    SafeMeets P Q fp D :=
  fun st hP => ⟨hrun st hP, fun st' c hr => ⟨hQ st st' c hP hr, hfp st st' c hP hr⟩⟩

/-- `language_complete` restricted to safe blocks: every correct block `D` is a
source program `.asm D` that is accepted as safe and has exactly the runs and
costs of `D`. No optimization is lost. -/
theorem safe_language_complete {P Q fp} {D : List Instr}
    (hrun : ∀ st, P st → ∃ st' c, MRun D st st' c)
    (hQ : ∀ st st' c, P st → MRun D st st' c → Q st st')
    (hfp : ∀ st st' c, P st → MRun D st st' c → Frame fp st st') :
    ∃ s : Stmt, s = .asm D ∧ SafeMeets P Q fp D ∧
      ∀ st st' c, Eval s st st' c ↔ MRun D st st' c :=
  ⟨.asm D, rfl, safe_complete hrun hQ hfp, fun _ _ _ => ⟨fun | .asm h => h, fun h => .asm h⟩⟩

/-- `SafeMeets` is exactly the conjunction of the three requirements. -/
theorem safe_iff {P Q fp} {D : List Instr} :
    SafeMeets P Q fp D ↔
      (∀ st, P st → ∃ st' c, MRun D st st' c) ∧
      (∀ st st' c, P st → MRun D st st' c → Q st st' ∧ Frame fp st st') :=
  ⟨fun h => ⟨fun st hP => (h st hP).1, fun st st' c hP hr => (h st hP).2 st' c hr⟩,
   fun ⟨a, b⟩ st hP => ⟨a st hP, fun st' c hr => b st st' c hP hr⟩⟩

/-! ## (3) Regression: a stray store outside the footprint is rejected -/

/-- Stores 7 at address 5; the declared footprint is only address 3. -/
def stray : List Instr := [.basic (.li 0 5), .basic (.li 1 7), .basic (.st 0 1)]

def st0 : MSt := ⟨fun _ => 0, fun _ => 0⟩

theorem stray_runs : ∃ st' c, MRun stray st0 st' c ∧ st'.mem 5 = 7 := by
  refine ⟨execB (.st 0 1) (execB (.li 1 7) (execB (.li 0 5) st0)), bcost (.li 0 5) + (bcost (.li 1 7) + (bcost (.st 0 1) + 0)), ?_, rfl⟩
  · exact Steps.cast (.step (i := .basic (.li 0 5)) rfl rfl <|
      .step (i := .basic (.li 1 7)) rfl rfl <|
      .step (i := .basic (.st 0 1)) rfl rfl .refl) rfl rfl rfl

theorem stray_not_safe : ¬ SafeMeets (fun _ => True) (fun _ _ => True) (· = 3) stray := by
  intro h
  obtain ⟨st', c, hr, h5⟩ := stray_runs
  have := ((h st0 trivial).2 st' c hr).2 5 (by decide)
  rw [h5] at this; exact absurd this (by decide)

end FormLang.Experiments.SafeAsm

#print axioms FormLang.Experiments.SafeAsm.safe_sound
#print axioms FormLang.Experiments.SafeAsm.safe_complete
#print axioms FormLang.Experiments.SafeAsm.safe_language_complete
#print axioms FormLang.Experiments.SafeAsm.stray_not_safe
