import FormLang.Architecture.ServiceResidentBootstrapAttach
import FormLang.Architecture.ServiceResidentBootstrapHorizon
import FormLang.Architecture.ServiceResidentBootstrapLimit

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

/-- The horizon cannot be attained without a stop: the first publication
has already consumed one serial. A stop may be a forever-quiet reader
or a missing wake; termination of physical execution is not asserted. -/
theorem Source.closed (r : Source ram x ie st d irq q v h b s j y) (f : Controller.Inputs) :
    ∃ rows out xs dst, Run ram x ie st d irq q v h b s j y f rows out xs dst ∧
      Final dst ∧ Safe ram x h st d irq dst ∧ xs.length < 2^64 := by
  obtain ⟨_,_,_,_,path,_,final⟩ := r.horizon f (2^64)
  obtain ⟨_,_,turns,_,bound⟩ := path.limit
  have short := Nat.lt_of_le_of_lt turns bound
  exact ⟨_,_,_,_,path,final.resolve_right (Nat.ne_of_lt short),path.safe,short⟩

/-- Observe the real first CALL and then service it on the original
streams. Header, first mask, batch and controller state are outputs;
there is no approval, RESP/ACK walk or later availability premise. -/
theorem continue_at {rs} (boot : Startup.Run ram cpu plan x)
    (run : Relay.execute x ie st d irq q = some (.active v,rs))
    (done : Relay.Terminal (.active v)) :
    ∃ h b s j y, Source ram x ie st d irq q v h b s j y ∧
      ∀ f, ∃ rows out xs dst, Run ram x ie st d irq q v h b s j y f rows out xs dst ∧
        Final dst ∧ Safe ram x h st d irq dst ∧ xs.length < 2^64 := by
  obtain ⟨_,_,_,_,_,src⟩ := attached boot run done
  exact ⟨_,_,_,_,_,src,src.closed⟩

#print axioms Source.closed
#print axioms continue_at

end FormLang.Architecture.ServiceResidentWitnessElf.Bootstrap
