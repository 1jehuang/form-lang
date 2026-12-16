import FormLang.Architecture.ServiceResidentSharedBounds
import FormLang.Architecture.ServiceResidentSharedRun
import FormLang.Architecture.ServiceResidentSharedSlots

namespace FormLang.Architecture.ServiceResidentWitnessElf.Nonce.Shared
open Backend.X64 (XSt)
open ServiceResidentWipe ServiceResidentBus
open BootByteWalk (Bytes word)
open ServicePilotWirePoll (Status)

variable {ram cpu plan x}

/-- No repacking or reinitialization at the live initial CALL. This includes
arbitrary high bits in unaligned keys and in private slots. -/
theorem start_eq (boot : Startup.Run ram cpu plan x) :
    install (Prime.image x.m.mem) (.prior (.setup (Prime.start x))) =
      .prior (.setup (Prime.start x)) := by
  have init : fill (Prime.image x.m.mem) x.m.mem = x.m.mem := by
    funext a
    unfold fill
    split
    · rfl
    · next h => exact (initial_word boot _ (by omega) (fun e => h (.inl e))).symm
  simp only [install,prior,setup,Prime.start,init]

theorem stable_image (m : Bytes) (p : Prime.Mem) :
    Stable (Prime.image p) (Prime.image (fill m p)) := by
  rw [image]
  intro a h
  exact ite_eq_left h

#print axioms start_eq
#print axioms stable_image
end FormLang.Architecture.ServiceResidentWitnessElf.Nonce.Shared
