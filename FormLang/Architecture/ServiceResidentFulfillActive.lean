import FormLang.Architecture.ServiceResidentFulfillDelivery
import FormLang.Architecture.ServiceResidentFulfillBootWake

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
variable {w : Sys.KResident.State} {bs : List Batch}
variable {old fresh : Book} {visits : List Exchange} {tape : Sys.KResident.Stream.Trace}

/-- Exact first scheduler CALL clock in the fixed 64-bit resident projection. -/
theorem activated (boot : Startup.Run ram cpu plan x) (policy : Controller.Inputs)
    (vfy : Verified h old visits w fresh (b::bs) tape)
    (all : Supply st (offered tape.input tail) irq 0 0 (schedule h (b::bs)) j) :
    ∃ k v, ∀ ie, Relay.Limit x ie st (offered tape.input tail) irq k (.active v) ∧
      ∀ q, ticks q = k → ∃ u, Relay.execute x ie st (offered tape.input tail) irq q =
        some (.active u,(Nonce.Shared.traffic x q).2) ∧ Relay.Terminal (.active u) := by
  obtain ⟨_, _, _, a⟩ := delivery (f := policy) boot vfy all
  have en := first_wake boot a.search.header.start all a.search.check.seen
  obtain ⟨_, _, _, v, _, _, _, _, go⟩ := Relay.paid boot a.toDelivery irq en
  refine ⟨_, v, fun ie => ⟨(go ie).1, ?_⟩⟩
  intro q time
  have path := ((go ie).2 q time).1
  obtain ⟨_, _, run, done⟩ := ((go ie).1.first q).mpr time
  rw [path] at run
  cases run
  exact ⟨_, path, done⟩

#print axioms activated
end FormLang.Architecture.ServiceResidentWitnessElf.Fulfill
