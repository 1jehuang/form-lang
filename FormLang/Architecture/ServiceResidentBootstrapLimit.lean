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

theorem Run.limit (r : Run ram x ie st d irq q v h b s j y f rows out xs dst) :
    0 < rows.length ∧ rows.length ≤ 16 ∧ xs.length ≤ (log rows xs).length ∧
    (log rows xs).length ≤ 16*(xs.length+1) ∧ (log rows xs).length < 2^64 := by
  simp only [log, List.length_append, List.length_map]
  have first := r.first
  cases r.rest with
  | drained _ _ later =>
    obtain ⟨pos, cap, _⟩ := Roundtrip.progress first rfl
    obtain ⟨fit, turns, _⟩ := later.limit
    have upper := later.budget.2.2.2.1
    exact ⟨pos, cap, by omega, by omega, fit⟩
  | refused =>
    obtain ⟨rs, last, eq, _⟩ := first.path.volume.2.2.2 _ rfl
    have cap := Nat.le_trans first.budget.1 first.budget.2.1
    have pos : 0 < rows.length := by simp [eq]
    simp only [records, List.flatMap_nil, List.length_nil]
    omega

#print axioms Run.limit

end FormLang.Architecture.ServiceResidentWitnessElf.Bootstrap
