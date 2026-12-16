import FormLang.Architecture.ServiceResidentInterleaveFactor
import FormLang.Architecture.ServiceResidentDoneWhole
import FormLang.Architecture.ServiceResidentDoneReplay
import FormLang.Architecture.ServiceResidentMaskChecked

namespace FormLang.Architecture.ServiceResidentWitnessElf.Done.Bus
open Backend.X64
open ServicePilotWirePoll (Status)
open ServiceResidentWipe ServiceResidentBus
open BootByteWalk (Bytes)
open Nonce.Shared (backing fill blend)
open Enroll (S Core machine point)
open Enroll.Fabric (overlay)

/-- A nonempty verified mask first completes at search in the resident projection. -/
theorem branch {ram x inputs st d j h bs tr u book s lo hi f v}
    (a : Enroll.Started ram x st d h s)
    (c : Mask.Continued ram x inputs st d j h bs tr u book s lo hi f v)
    (more : bs ≠ []) (ie : Bool) :
    Finished x ie st d f (Enroll.price s.reads h + Mask.acceptedCost (lo-s.reads) (hi-lo))
      (.active v) := by
  have pc : v.pc = 0x11e4c0 := by simpa [more] using c.branch
  have path := Flow.whole (.cpu c.run.path) a ie
  refine Done.finished ?_ pc
  simpa [hand, pc] using path

#print axioms branch

end FormLang.Architecture.ServiceResidentWitnessElf.Done.Bus
