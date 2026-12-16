import FormLang.Architecture.ServiceResidentOuterDefs
import FormLang.Architecture.ServiceResidentState
import FormLang.Architecture.ServiceResidentRing

namespace FormLang.Architecture.ServiceResidentWitnessElf.Outer
open Backend.X64 (XSt)
open ServiceResidentDma (reserved)
open ServicePilotLiveDecode (bytes)
open BootByteWalk (Bytes)

theorem scheduled {x y} (f : Scheduler.Frame x y) : Keeps x y := by
  intro a off
  unfold reserved at off
  exact f.keep a (by unfold Scheduler.GP; omega) (by unfold Scheduler.Private; omega)

theorem received {h s b x} (ok : Sys.KResident.Batch.Valid h s b) (hi : s.cursor < 16)
    (empty : Intake.Pending x []) : Keeps x (Controller.intake x b) := by
  apply Keeps.trans _ (scheduled (Scheduler.activate_frame (Intake.receive x b) b.mask))
  intro a off
  unfold reserved at off
  exact (Intake.load ok hi empty).2.2 a (by omega)

theorem advance (x : XSt) : Keeps x (Scheduler.advance x) :=
  scheduled (Scheduler.advance_frame x)

#print axioms scheduled
#print axioms received
#print axioms advance

end FormLang.Architecture.ServiceResidentWitnessElf.Outer
