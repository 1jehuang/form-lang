import FormLang.Stage2.ModuleGuestSafeRoot
import FormLang.Stage2.ModuleGuestGuardEntry
import FormLang.Stage2.ModuleGuestLinux

/-! Slot 16 instruction safety for every input and initial scratch image.
Validation, all three passes and publication are covered, including every
refusal route. Neither a return nor successful parsing is a premise. -/
namespace FormLang.Stage2.ModuleGuest.Safety

/-- Transfer the complete source guard to every instruction reachable in
its actual lowering. Only the 23 named registers and guest RAM must fit. -/
theorem reachable {s : Isa.MSt} {code : List Isa.Instr}
    (lower : NamedControl.lower B.entry = some code) (fit : Fits (NamedScalar.view 23 s)) :
    Backend.Rv64.ReachableSafe code LinuxSeed.guestWords 0 s := by
  obtain ⟨valid,rfl⟩ := NamedControl.lower_iff.mp lower
  have zero (p : Cursor) : NamedControl.offset p p = 0 := Nat.sub_self _
  have checked := @entry (NamedScalar.view 23 s) rootEntry valid ⟨[],rfl⟩ s rfl fit
  rw [zero,Int.natCast_zero] at checked
  exact @checked

/-- The verified Linux image identifies the slot's code. The private entry
ABI supplies word representation, not address or addition safety. -/
theorem safe_of_entry {bs : Artifact.Bytes} {w : LinuxExec.Window} {x : LinuxExec.State}
    (ok : LinuxSeed.verify bs = true) (entry : LinuxExec.Entry w x) : Safe w x := by
  have lower : NamedControl.lower B.entry = some program.code := (verified_code ok).1.lowered
  apply reachable lower
  exact ⟨fun i => entry.rel.word (r := i.val) (by omega),fun _ h => entry.rel.mword h⟩

end FormLang.Stage2.ModuleGuest.Safety
