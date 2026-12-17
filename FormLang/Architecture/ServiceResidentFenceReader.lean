import FormLang.Architecture.ServiceResidentFenceRegion

namespace FormLang.Architecture.ServiceResidentWitnessElf.Fence
open Backend.X64
open Enroll (S machine)
open Sys.KResident (Header Batch Entry)
open Sys.KService (Bank)
open Sys.KServiceSession (Frame)
open ServicePilotWirePoll (Status)
open ServicePilotLiveDecode (bytes)
open ServiceResidentDma (reserved)
open ServiceResidentBus (Pulse ticks)
open ServiceResidentWipe
open Circulate (Row End Boundary BatchRun Attempt Chain)
open Roundtrip (Port Turn Session Leg Result Admit Arrive)
open Repeat (Channels)
open Resume (Work Report)
variable {origin : XSt} {st d : Status} {irq : Mask.Supply} {s t : S} {i n : Nat}

theorem masked (c : Mask.Path st d irq n s t) : Outside (machine s) (machine t) := by
  intro p off
  apply c.keep p
  unfold reserved at off
  unfold Mask.Away
  omega

theorem decision (c : Renew.Decision origin i st d irq s n t) :
    Outside (machine s) (machine t) := by
  cases c with
  | refused reason _ _ => exact masked reason.2.path
  | search selected _ _ => exact masked selected.mask.path
  | stop selected _ _ mem => exact (masked selected.mask.path).trans (Outside.same mem)

#print axioms masked
#print axioms decision

end FormLang.Architecture.ServiceResidentWitnessElf.Fence
