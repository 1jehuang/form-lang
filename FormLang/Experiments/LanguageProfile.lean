import FormLang.Experiments.AsmTwiceOptimal

/-! A profile indexes required tasks by a type. Candidates are identified by emitted
Form ISA code, not source spelling. The metric here is static instruction count.
Admission is task-specific; it is not a claim that every program solves every task. -/
namespace FormLang.Experiments.LanguageProfile
open FormLang.Isa

abbrev Code := List Instr
structure Profile (Task : Type) where
  meets : Task → Code → Prop
  reference : Task → Code
  reference_correct : ∀ t, meets t (reference t)

abbrev Admission (Task : Type) := Task → Code → Prop

variable {Task : Type} (p : Profile Task) (adm : Admission Task)

def Sound : Prop := ∀ t c, adm t c → p.meets t c

/-- A different implementation may serve each task, but its size must match
or beat the supplied correct reference. The reference need not be optimal. -/
def CompetitiveCoverage : Prop :=
  ∀ t, ∃ c, adm t c ∧ c.length ≤ (p.reference t).length

def Passes : Prop := Sound p adm ∧ CompetitiveCoverage p adm

theorem empty_fails (h : Nonempty Task) : ¬ Passes p (fun _ _ => False) := by
  rintro ⟨_, covers⟩
  obtain ⟨t⟩ := h
  obtain ⟨_, impossible, _⟩ := covers t
  exact impossible

def doubling : Profile Unit where
  meets _ := Asm.Doubles
  reference _ := Asm.twice
  reference_correct _ := Asm.twice_shortest.1

/-- Same feasible workload: the empty language is sound but fails, whereas
admitting the proved one-instruction implementation passes. -/
theorem doubling_nonvacuity : Sound doubling (fun _ _ => False) ∧
    ¬ Passes doubling (fun _ _ => False) ∧
    Passes doubling (fun _ c => c = Asm.twice) := by
  refine ⟨fun _ _ h => h.elim, empty_fails doubling ⟨()⟩, ?_, ?_⟩
  · intro t c h
    subst c
    exact doubling.reference_correct t
  · intro _
    exact ⟨Asm.twice, rfl, Nat.le_refl _⟩
end FormLang.Experiments.LanguageProfile
