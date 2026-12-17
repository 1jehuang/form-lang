import FormLang.Architecture.ServiceResidentFulfillPrefix
import FormLang.Architecture.ServiceResidentFulfillPayload

namespace FormLang.Architecture.ServiceResidentWitnessElf.Fulfill
open Backend.X64
open ServicePilotWirePoll (Status)
open Enroll (S machine)
open Sys.KResident (Header Batch Entry)
open Circulate (Row End invoice)
open Roundtrip (Port Turn Session Safe Final Leg Result)
open ServiceResidentBus (Pulse ticks)
open Bootstrap (Source log Endpoint Released)
open ServiceResidentWipe
open Sys.KResident (Dialogue play readBatch readBatch_iff readHeader readHeader_iff bank)
open Sys.KServiceSession (Frame)
open Sys.KService (Bank)
open ServiceResident.Grant (Verified offered)
open Sys.KResident.Review (Book Exchange view)
open ServiceResident.Raw (Follows)
open Traffic (Op Walk Poll schedule stream send receive exchange advance rounds)
open Circulate (BatchRun Chain)
open Roundtrip (Ready Admit Arrive)

variable {ram : BootByteWalk.Bytes} {cpu x : XSt} {plan : ServicePilotProbeBoot.Plan}
variable {st d : Status} {irq : Mask.Supply} {h : Header} {s : S} {bs : List Batch} {j lo hi : Nat}

theorem first_wake (boot : Startup.Run ram cpu plan x) (a : Enroll.Started ram x st d h s)
    (all : Supply st d irq 0 0 (schedule h bs) j) (seen : Mask.Seen st d s lo hi) :
    Mask.Enough irq s.reads (lo-s.reads-1) := by
  have start := enrolled boot a all
  cases bs <;>
    obtain ⟨_, _, _, low, _, enough, _⟩ := sample (s := s) start <;>
    rw [← (low.unique seen.low).1] <;> exact enough

#print axioms first_wake
end FormLang.Architecture.ServiceResidentWitnessElf.Fulfill
