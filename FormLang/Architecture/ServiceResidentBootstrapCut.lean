import FormLang.Architecture.ServiceResidentBootstrapPulse
import FormLang.Architecture.ServiceResidentBootstrapView

namespace FormLang.Architecture.ServiceResidentWitnessElf.Bootstrap
open Backend.X64
open ServicePilotWirePoll (Status)
open Enroll (S machine)
open Packet (Code)
open Sys.KService (Bank)
open Sys.KResident (Header Batch Entry State play Store History play_history)
open Sys.KReady.Progress (Call Round Drain Fragment Invocation drain_play maskFlag)
open ServicePilotRecurring (counter)
open ServicePilotLiveDecode (bytes)
open Sys.KService (Request)
open Sys.KServiceSession (Frame)
open Repeat (Channels)
open Resume (Work Report)
open Circulate (Boundary Credit BatchRun Row End invoice)
open ServiceResidentWipe
open Roundtrip (Port Ready Turn Session Safe Final records Leg)
open ServiceResidentBus (Pulse ticks)
open Enroll.Fabric (overlay)
open Roundtrip (Result)
variable {ram : BootByteWalk.Bytes} {cpu x : XSt} {plan : ServicePilotProbeBoot.Plan}
variable {ie : Bool} {st d : Status} {irq : Mask.Supply} {q : List Pulse}
variable {h : Header} {b : Batch} {s y v : S} {j n : Nat}
variable {f : Controller.Inputs} {rows : List Row} {out : End}
variable {xs : List Leg} {dst : Result}

/-- No synthetic transition charge at the CALL, an ACK, NEXT, or OUT.
The original pulse trace is needed only up to the first scheduler CALL.
A service event is a reference charge; this does not model additional
exterior events between or inside later instructions. -/
theorem Run.cut (r : Run ram x ie st d irq q v h b s j y f rows out xs dst) {rs k}
    (boot : Startup.Run ram cpu plan x)
    (actual : Relay.execute x ie st d irq q = some (.active v,rs))
    (le : k ≤ cost q rows out xs) : View ram x ie st d irq q rs v h b s j y f rows out xs dst k := by
  rcases Nat.eq_or_lt_of_le le with eq | lt
  · rw [eq]
    exact .endAt r.safe
  by_cases prior : k < ticks q
  · obtain ⟨_,_,_,_,_,_,split,eq,front,cut,live,rest,same⟩ :=
      pulse boot actual r.src.packet.entry.2.1 prior
    rw [← eq]
    exact .launch split front cut live rest same
  by_cases batch : k < ticks q + invoice rows out
  · obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt prior)
    exact r.batch_cut rs (Nat.lt_of_add_lt_add_left batch)
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt batch)
  unfold cost at lt
  obtain ⟨i,a,m,ix,eq,within,past,cut⟩ := r.later (Nat.lt_of_add_lt_add_left lt)
  rw [eq]
  exact .turn ix within past cut

#print axioms Run.cut

end FormLang.Architecture.ServiceResidentWitnessElf.Bootstrap
