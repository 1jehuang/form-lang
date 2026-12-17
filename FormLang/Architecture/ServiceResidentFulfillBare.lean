import FormLang.Architecture.ServiceResidentFulfillEmpty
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
variable {st d tail : Status} {irq : Mask.Supply} {h : Header} {j : Nat}
variable {f : Controller.Inputs} {w : Sys.KResident.State} {bs : List Batch}
variable {old fresh : Book} {visits : List Exchange} {tape : Sys.KResident.Stream.Trace}

/-- Empty approval on mixed pulses in the fixed 64-bit resident projection. -/
theorem bare (boot : Startup.Run ram cpu plan x) (policy : Controller.Inputs)
    (vfy : Verified h old visits w fresh [] tape)
    (all : Supply st (offered tape.input tail) irq 0 0 (schedule h []) j) :
    ∃ k u, ∀ ie, Relay.Limit x ie st (offered tape.input tail) irq k u ∧
      ∀ q, ticks q = k → ∃ r, Relay.execute x ie st (offered tape.input tail) irq q =
        some (r,(Nonce.Shared.traffic x q).2) ∧ Relay.Terminal r ∧
        Done.Bus.output x r = some (0xf4,Scrub.codeFor true) ∧ Done.reads r = j ∧
        Done.cursor r = tape.input.length ∧ Done.Bus.sent r = tape.output ∧ Released x q r := by
  obtain ⟨s, lo, hi, a⟩ := empty (f := policy) boot vfy all
  obtain ⟨t, _, go⟩ := a.result irq (first_wake boot a.header.start all a.check.seen)
  refine ⟨_, _, fun ie => ⟨(go ie).1, ?_⟩⟩
  intro q time
  obtain ⟨run, terminal, port, reads, cursor, sent, _⟩ := (go ie).2 q time
  have order := Traffic.ordered vfy.run
  refine ⟨_, run, terminal, port, reads, ?_, ?_, Bootstrap.released boot run (by rw [port]; simp)⟩
  · rw [order.rx] at cursor
    exact cursor
  · rw [order.tx] at sent
    exact sent

#print axioms bare
end FormLang.Architecture.ServiceResidentWitnessElf.Fulfill
