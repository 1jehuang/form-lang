import FormLang.Architecture.ServiceResidentBootstrapRun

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

/-- At a live endpoint the projected counter charges exactly the work in the full log. -/
theorem Run.timer (r : Run ram x ie st d irq q v h b s j y f rows out xs dst)
    {p} (live : dst = .next p) :
    counter p.cpu = ((log rows xs).filterMap ServiceResidentCalls.work).length := by
  obtain ⟨src, first, rest⟩ := r
  cases rest with
  | refused => contradiction
  | drained _ _ later =>
    rw [later.timer live, log, List.filterMap_append, List.length_append,
      first.path.prefix.1, first.path.volume.2.1 _ _ _ rfl, List.take_length]
    have timer := first.path.timer.1
    rw [src.packet.zero, Nat.zero_add] at timer
    exact congrArg (· + _) timer

#print axioms Run.timer

end FormLang.Architecture.ServiceResidentWitnessElf.Bootstrap
