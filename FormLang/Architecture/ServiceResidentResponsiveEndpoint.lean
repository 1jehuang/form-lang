import FormLang.Architecture.ServiceResidentResponsiveTerminal
import FormLang.Architecture.ServiceResidentResponsiveFront
import FormLang.Architecture.ServiceResidentResponsiveExit

namespace FormLang.Architecture.ServiceResidentWitnessElf.Responsive
open Backend.X64
open ServicePilotWirePoll (Status)
open Enroll (S machine)
open Sys.KResident (Header Batch Entry)
open Circulate (Row End invoice)
open Roundtrip (Port Turn Session Safe Final Leg Result)
open ServiceResidentBus (Pulse ticks)
open Bootstrap (Source log Endpoint Released)
open ServiceResidentWipe
variable {ram : BootByteWalk.Bytes} {cpu x : XSt} {plan : ServicePilotProbeBoot.Plan}
variable {ie : Bool} {st d : Status} {irq : Mask.Supply} {q : List Pulse}
variable {h : Header} {b : Batch} {s y v : S} {j n : Nat}
variable {f : Controller.Inputs} {rows : List Row} {out : End}
variable {xs : List Leg} {dst : Result}
variable {cap : Nat}

/-- The same parsed CALL works for *every* service input family. It does
not need to be approved by a later ACK or a predicting host. -/
theorem complete {u} (live : ResponsiveInput st irq) (e : Endpoint ram x ie st d irq q u)
    (f : Controller.Inputs) : ∃ n t, Finish ram x ie st d irq q f u n t := by
  rcases e with rel | ⟨_,_,_,_,_,_,rfl,_,more⟩
  · exact ⟨_,_,.prior rel⟩
  obtain ⟨_,_,_,_,r,stop,_⟩ := more f
  obtain ⟨_,_,_,rfl,_⟩ := exited live r stop
  exact ⟨_,_,.service r⟩

/-- The initial CPU can be scheduled with an arbitrary ordered mix of
exterior pulses. The chosen count concerns CPU ticks, not exterior traffic.
All later continuations are the sequential service projection. -/
theorem Frontier.atTicks {u} (front : Frontier ram x ie st d irq n u)
    (boot : Startup.Run ram cpu plan x) (live : ResponsiveInput st irq)
    (q : List Pulse) (eq : ticks q = n) :
    ∃ state rs, Relay.execute x ie st d irq q = some (state,rs) ∧ Relay.Terminal state ∧
      Endpoint ram x ie st d irq q state ∧
      ∀ f, ∃ k t, Finish ram x ie st d irq q f state k t ∧ n ≤ k ∧ Clean x t := by
  obtain ⟨state,rs,path,term⟩ := (front.clock.first q).mpr eq
  have e := Bootstrap.endpoint boot path term
  refine ⟨state,rs,path,term,e,fun f => ?_⟩
  obtain ⟨k,t,r⟩ := complete live e f
  exact ⟨k,t,r,eq ▸ r.charged,r.clean⟩

#print axioms complete
#print axioms Frontier.atTicks

end FormLang.Architecture.ServiceResidentWitnessElf.Responsive
