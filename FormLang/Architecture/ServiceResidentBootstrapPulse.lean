import FormLang.Architecture.ServiceResidentBootstrapTotal
import FormLang.Architecture.ServiceResidentBusAppend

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

/-- Restart the fixed resident projection at any earlier CPU pulse on this trace. -/
theorem pulse {rs k} (boot : Startup.Run ram cpu plan x)
    (actual : Relay.execute x ie st d irq q = some (.active v,rs))
    (done : Relay.Terminal (.active v)) (lt : k < ticks q) :
    ∃ a b u before more t, q = a ++ .cpu :: b ∧ ticks a = k ∧
      Relay.execute x ie st d irq a = some (u,before) ∧
      Relay.Cut ram x ie st d irq a u before t ∧ ¬Relay.Terminal u ∧
      Relay.run x ie st d irq (.cpu :: b) u = some (.active v,more) ∧ before ++ more = rs := by
  obtain ⟨_, _, lim⟩ := (Relay.observed boot actual done).time
  obtain ⟨a, b, eq, count⟩ := ServiceResidentBus.split q k lt
  rw [eq] at actual
  obtain ⟨u, before, more, pre, rest, join⟩ := Relay.split actual
  obtain ⟨t, cut⟩ := Relay.cut boot pre
  refine ⟨a, b, u, before, more, t, eq, count, pre, cut, ?_, rest, join⟩
  intro stop
  exact (Nat.ne_of_lt lt) (count.symm.trans ((lim.first a).mp ⟨u, before, pre, stop⟩))

#print axioms pulse
end FormLang.Architecture.ServiceResidentWitnessElf.Bootstrap
