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
variable {st tail : Status} {irq : Mask.Supply} {h : Header} {b : Batch} {j : Nat}
variable {f : Controller.Inputs} {w : Sys.KResident.State} {bs : List Batch}
variable {old fresh : Book} {visits : List Exchange} {tape : Sys.KResident.Stream.Trace}

/-- First scheduler CALL evidence in the fixed 64-bit resident projection. -/
theorem delivery (boot : Startup.Run ram cpu plan x) (vfy : Verified h old visits w fresh (b::bs) tape)
    (a : Supply st (offered tape.input tail) irq 0 0 (schedule h (b::bs)) j) :
    ∃ s lo hi, Relay.Delivery ram x f st (offered tape.input tail) j h b bs tape w fresh s lo hi := by
  have approval := masked (f := f) (tail := tail) boot vfy a
  obtain ⟨s, lo, hi, found⟩ := Done.Bus.search boot approval vfy (by simp) a.poll
  exact ⟨s, lo, hi, Relay.delivery boot (Submit.delivery boot found vfy a.poll)⟩

#print axioms delivery
end FormLang.Architecture.ServiceResidentWitnessElf.Fulfill
