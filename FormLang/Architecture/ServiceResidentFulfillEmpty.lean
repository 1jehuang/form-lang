import FormLang.Architecture.ServiceResidentFulfillApproval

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

open ServiceResident
variable {ram : BootByteWalk.Bytes} {cpu x : XSt} {plan : ServicePilotProbeBoot.Plan}
variable {st d tail : Status} {irq : Mask.Supply} {h : Header} {j : Nat}
variable {f : Controller.Inputs} {w : Sys.KResident.State} {bs : List Batch}
variable {old fresh : Book} {visits : List Exchange} {tape : Sys.KResident.Stream.Trace}

/-- No-batch STOP certificate in the fixed 64-bit resident projection. -/
theorem empty (boot : Startup.Run ram cpu plan x) (vfy : Verified h old visits w fresh [] tape)
    (a : Supply st (offered tape.input tail) irq 0 0 (schedule h []) j) :
    ∃ s lo hi, Relay.Stopped ram x f st (offered tape.input tail) j h tape w fresh s lo hi := by
  obtain ⟨s, lo, hi, paid⟩ := Done.paid boot (masked (f := f) (tail := tail) boot vfy a)
  exact ⟨s, lo, hi, Relay.stopped boot (Done.Bus.stopped boot paid)⟩

#print axioms empty
end FormLang.Architecture.ServiceResidentWitnessElf.Fulfill
