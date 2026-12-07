import FormLang.Backend.Rv64Proof

/-! `Rel` is a representation relation, not a promise that every native payload
implements a source operation. The observation here is x5 (source register 0),
not scratch x4. Competitors are arbitrary modeled payloads entered with only
`Rel`; this does not assert that two scratch values occur after a fixed boot,
that x5 is a platform calling-convention return register, or that a payload
whose result depends on scratch is legal under a scratch-independent ABI. -/
namespace FormLang.Experiments.Rv64RemainingGap
open Backend.Rv64 Isa

def sourceEntry : MSt := ⟨fun _ => 0, fun _ => 0⟩
def entry (scratch : Nat) : RSt :=
  ⟨fun r => if r = 3 then GP_VA else if r = 4 then scratch else 0, fun _ => 0⟩

theorem entry_rel (v : Nat) : Rel GP_VA 1 sourceEntry (entry v) := by
  refine ⟨rfl, ?_, by intros; change 0 < 18446744073709551616; decide, by intros; rfl, by intros; change 0 < 18446744073709551616; decide, by decide⟩
  intro r _
  simp [entry, sourceEntry, show 5+r ≠ 3 by omega, show 5+r ≠ 4 by omega]

def copyScratch : RInstr := .add 5 4 0
def payload : List RInstr := [copyScratch, .ecall]

theorem payload_run (t : RSt) :
    RSteps payload 0 t 1 (exec1 copyScratch t) 1 ∧ fetchR payload 1 = some .ecall :=
  ⟨RSteps.one (i := copyScratch) rfl rfl, rfl⟩

/-- Even partial deterministic source observations cannot match this terminating
payload on every representation. A single `f` is chosen before the inputs;
`none` denotes no returned observation. This includes observing any fixed
source computation that gets only the source state, not its native witness. -/
theorem no_source_observation (f : MSt → Option Nat) :
    ¬ ∀ s t, Rel GP_VA 1 s t → f s = some ((exec1 copyScratch t).rd 5) := by
  intro hmatch
  have h0 : f sourceEntry = some 0 := hmatch _ _ (entry_rel 0)
  have h1 : f sourceEntry = some 1 := hmatch _ _ (entry_rel 1)
  rw [h0] at h1
  contradiction

end FormLang.Experiments.Rv64RemainingGap
