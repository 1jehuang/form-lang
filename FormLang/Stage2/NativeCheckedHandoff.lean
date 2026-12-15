import FormLang.Stage2.NativeFileHandoff

/-! Precommit comparison for the bootstrap's pinned ELF builds. The candidate
may be arbitrary, including a corrupt, correctly sized dump. Only the reference
and the descriptor/rename semantics need to be trusted for output integrity.
This does not attest the provenance of a matching candidate. -/
namespace FormLang.Stage2.NativeFileProtocol
open Artifact (Bytes)

/-- `none` includes extraction failure. Compare before opening the directory. -/
def checked (reference : Bytes) (candidate prior : Option Bytes) (obs : Option Stage)
    (renameOK : Bool) :=
  match candidate with
  | none => (false, prior)
  | some data => if data = reference then publish prior (some data) data.length obs renameOK
                 else (false, prior)

theorem checked_exact (reference : Bytes) (candidate prior : Option Bytes) (obs : Option Stage)
    (r : Bool) :
    checked reference candidate prior obs r =
      if candidate = some reference ∧ stage obs reference.length = some reference ∧ r then
        (true, some reference) else (false, prior) := by
  cases candidate with
  | none => simp [checked]
  | some data =>
    by_cases eq : data = reference
    · subst data
      rw [checked, ite_eq_left rfl, publish_refines]
      cases h : stage obs reference.length with
      | none => simp [Artifact.publish]
      | some tmp =>
        by_cases same : tmp = reference <;> simp [Artifact.publish, same]
    · simp [checked, eq]

end FormLang.Stage2.NativeFileProtocol

namespace FormLang.Stage2.NativeBootstrap
open Backend.Rv64 NativeFileProtocol

/-- Probe the universally quantified file contract with a successful descriptor
observation. No actual I/O success is required to recover the extracted bytes. -/
theorem machine_extract {file counter u} (exec : MachineRun file counter u)
    {m} (ram : NativePhysical.Corresponds m u) :
    extract (ramCells m) selfText.length = some file := by
  let obs : Stage := ⟨none, (1,1), file.length, file, file.length, some (1,1), none⟩
  have valid : stage (some obs) file.length = some file := by simp [stage, obs]
  have h := machine_file exec ram none true (some obs) true
  rw [ite_eq_left ⟨rfl,valid,rfl⟩, NativeFileProtocol.run] at h
  cases e : extract (ramCells m) selfText.length with
  | none => rw [e] at h; cases h
  | some data =>
    simp only [e, ite_true, publish_refines, Artifact.publication] at h
    obtain ⟨bs,eq,_,_,_,out⟩ := h
    exact eq.trans out.symm

/-- Any successful checked publication boots the next modeled generation,
even without correspondence between the guest dump and modeled memory. -/
theorem checked_reboot (first second : Nat) :
    ∃ img u, image seedCode = .ok img ∧ MachineRun (elf img).data.toList first u ∧
      ∀ candidate prior obs r out,
        checked (elf img).data.toList candidate prior obs r = (true, out) →
        ∃ bytes, out = some bytes ∧ bytes = output (targetMemory GP_VA u) ∧
          MachineGeneration bytes second := by
  obtain ⟨img,u,seed,run,eq,_,next⟩ := self_hosted first second
  refine ⟨img,u,seed,run,?_⟩
  intro candidate prior obs r out success
  rw [checked_exact] at success
  split at success
  · exact ⟨_, (congrArg Prod.snd success).symm, eq.symm, eq ▸ next⟩
  · cases success

end FormLang.Stage2.NativeBootstrap
