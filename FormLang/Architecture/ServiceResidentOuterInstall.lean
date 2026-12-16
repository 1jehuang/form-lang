import FormLang.Architecture.ServiceResidentOuterTrace
import FormLang.Architecture.ServiceResidentScrubInstall
import FormLang.Architecture.ServiceResidentFrontExterior

namespace FormLang.Architecture.ServiceResidentWitnessElf.Outer
open Backend.X64 (XSt)
open ServiceResidentDma (reserved)
open ServicePilotLiveDecode (bytes)
open BootByteWalk (Bytes)

theorem installed {mem x h} (valid : Sys.KResident.Header.Valid h)
    (armed : Startup.Armed mem x) : Keeps x (Controller.start x h) := by
  intro a off
  unfold reserved at off
  have e := BootBank.boot valid armed
  unfold Controller.start
  rw [Scheduler.install_frame _ a (by unfold Scheduler.GP; omega),
    Prologue.frame e.sp a (by omega), e.frame a (by omega) (by omega)]

theorem initial {ram cpu plan x} (boot : Startup.Run ram cpu plan x) :
    Trace ram [] (bytes x) [] :=
  ⟨Nonce.original boot, rfl⟩

#print axioms installed
#print axioms initial

end FormLang.Architecture.ServiceResidentWitnessElf.Outer
