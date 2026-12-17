import FormLang.Architecture.ServiceResidentBootstrapHistory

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

/-- Owner observations in the fixed 64-bit projection at any publication prefix. -/
theorem Run.isolated (r : Run ram x ie st d irq q v h b s j y f rows out xs dst)
    {owner : Nat} (k : Nat) {num t fs endN finalBank} (ref : History num t fs endN finalBank)
    (initial : Sys.KResident.bank h.accounts owner = t owner)
    (same : (Sys.KResident.owned owner ((log rows xs).take k)).map Entry.frame =
      (Sys.KResident.owned owner fs).map Entry.frame) :
    ∃ acc, History 0 (Sys.KResident.bank h.accounts) ((log rows xs).take k)
      ((log rows xs).take k).length acc ∧
      Sys.KResident.observation owner ((log rows xs).take k) acc =
        Sys.KResident.observation owner fs finalBank := by
  obtain ⟨_, hist, _⟩ := r.history
  rw [← List.take_append_drop k (log rows xs)] at hist
  obtain ⟨acc, pre, _⟩ := hist.split
  rw [Nat.zero_add] at pre
  exact ⟨acc, pre, pre.noninterference ref initial same⟩

/-- All projected publications use accounts enabled by the original header. -/
theorem Run.allowed (r : Run ram x ie st d irq q v h b s j y f rows out xs dst) :
    (log rows xs).map Entry.number = List.range' 1 (log rows xs).length ∧
    ∀ e ∈ log rows xs, e.frame.owner < 16 ∧ h.enabled.testBit e.frame.owner = true := by
  obtain ⟨_, hist, _⟩ := r.history
  refine ⟨hist.numbers.2, ?_⟩
  intro e he
  rcases List.mem_append.mp he with first | later
  · exact Roundtrip.enabled r.first e first
  cases r.rest with
  | drained _ _ session => exact session.allowed.2 e later
  | refused => simp [records] at later

#print axioms Run.isolated
#print axioms Run.allowed
end FormLang.Architecture.ServiceResidentWitnessElf.Bootstrap
