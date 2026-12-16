import FormLang.Architecture.ServiceResidentDone

namespace FormLang.Architecture.ServiceResidentWitnessElf.Done.Bus
open Backend.X64
open ServicePilotWirePoll (Status)
open ServiceResidentWipe ServiceResidentBus
open BootByteWalk (Bytes)
open Nonce.Shared (backing fill blend)
open Enroll (S Core machine point)
open Enroll.Fabric (overlay)

/-- The aligned mask and call slots lie inside the projected write set. -/
theorem fixed {x st d f n s t} (a : Enroll.Fabric.Fixed x s) (p : Flow st d f n s t) :
    Enroll.Fabric.Fixed x t := by
  intro q outside
  have away : Mask.Away (q - q % 8) := by
    unfold Written Scanned at outside
    unfold Mask.Away
    omega
  refine Eq.trans ?_ (a q outside)
  unfold Prime.image
  rw [p.effect.1 _ away]

theorem start_frame {ram cpu plan x st d h s} (boot : Startup.Run ram cpu plan x)
    (a : Enroll.Started ram x st d h s) : Enroll.Fabric.Fixed x s := by
  cases Enroll.Fabric.reached boot (a.clock false).actual with
  | header _ frame _ => exact frame

#print axioms fixed
#print axioms start_frame

end FormLang.Architecture.ServiceResidentWitnessElf.Done.Bus
