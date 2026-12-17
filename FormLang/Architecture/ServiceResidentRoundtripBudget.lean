import FormLang.Architecture.ServiceResidentRoundtripTurn

namespace FormLang.Architecture.ServiceResidentWitnessElf.Roundtrip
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

variable {ram : BootByteWalk.Bytes} {origin : XSt} {h : Header} {f : Controller.Inputs}
variable {p : Port} {s : S} {u w : Status} {irq : Mask.Supply}
variable {k m : Nat} {rows : List Row} {dst : Result}

private theorem admitted (a : Admit origin u w irq p k m s) :
    173 ≤ k ∧ k ≤ 96000077 ∧ 36 ≤ m := by
  cases a with
  | search sent pick _ =>
    obtain ⟨low, _, upper, _⟩ := Notify.Finish.bounds sent
    exact ⟨low, upper _ rfl, (Mask.charge (Nat.sub_pos_of_lt pick.low)
      (Nat.sub_pos_of_lt pick.high) pick.cap).1⟩

/-- Fixed resident projection charges, not hardware cycles. The mask wait
has a minimum on continuation but no deadline is assumed. -/
theorem Turn.budget (r : Turn ram origin h f u w irq p rows k m dst) :
    173 ≤ k ∧ k ≤ 41312552167 ∧ rows.length ≤ 16 ∧ (∀ q, dst = .next q → 36 ≤ m) := by
  cases r with
  | broken sent | quiet sent _ | parked sent _ =>
    obtain ⟨low, high, _⟩ := Notify.Finish.bounds sent
    exact ⟨low, by omega, by decide, fun _ eq => nomatch eq⟩
  | @stop _ _ _ t sent _ ret =>
    obtain ⟨low, high, _⟩ := Notify.Finish.bounds sent
    have wipe : Done.extra t ≤ 20524 := by
      simp only [Done.extra, ret, ite_true, Scrub.cost]
      split <;> decide
    exact ⟨by omega, by omega, by decide, fun _ eq => nomatch eq⟩
  | declined input read =>
    obtain ⟨low, high, _⟩ := admitted input
    obtain ⟨_, cap, _⟩ := read.bound
    exact ⟨by omega, by omega, by decide, fun _ eq => nomatch eq⟩
  | served input run _ =>
    obtain ⟨low, high, mask⟩ := admitted input
    obtain ⟨len, size, _, cap⟩ := run.budget
    exact ⟨by omega, by omega, Nat.le_trans len size, fun _ _ => mask⟩

#print axioms Turn.budget

end FormLang.Architecture.ServiceResidentWitnessElf.Roundtrip
