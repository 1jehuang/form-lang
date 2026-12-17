import FormLang.Architecture.ServiceResidentResumeView
import FormLang.Architecture.ServiceResidentResumeLimits

namespace FormLang.Architecture.ServiceResidentWitnessElf.Resume
open Backend.X64
open ServicePilotWirePoll (Status)
open Enroll (S machine)
open Packet (Code)
open Sys.KService (Bank)
open Sys.KResident (Header Batch Entry State play Store play_history)
open Sys.KReady.Progress (Call Round Drain drain_play maskFlag)
open ServicePilotRecurring (counter)
open ServicePilotLiveDecode (bytes)
open Sys.KService (Request)
open Sys.KServiceSession (Frame)

/-- Reference charges for one served resident visit, not hardware cycles. -/
theorem price {ram origin h i count bank s u w b j y v f o}
    (a : Repeat.Leg ram origin h i count bank s u w b j y v f o) {rep}
    (paid : Served ram origin f h bank count v o rep) :
    754 ≤ o.span + bill o.entry ∧ o.span + bill o.entry ≤ 30913 ∧
    ((¬∃ q, Issue.choice o.sel o.entry = .run q) →
      o.span + bill o.entry = o.span + 681 ∧ o.span + bill o.entry ≤ 1086) ∧
    (1086 < o.span + bill o.entry ↔ ∃ q, Issue.choice o.sel o.entry = .run q) ∧
    ((∃ q, Issue.choice o.sel o.entry = .run q) → 4994 ≤ o.span + bill o.entry) := by
  obtain ⟨low, high, runs⟩ := a.bounds.1 paid.room
  obtain ⟨cost, cap, bypass, invoke⟩ := paid.work.limits
  have scan : 56 ≤ o.scan ∧ o.scan ≤ 296 := by
    have := a.lo
    have upper := a.hi
    unfold Repeat.Visit.scan
    omega
  unfold bill writing
  rw [← cost]
  by_cases run : ∃ q, Issue.choice o.sel o.entry = .run q
  · have span := runs.mpr run
    obtain ⟨q, eq⟩ := run
    obtain ⟨floor, delay⟩ := invoke q eq
    have yes : ∃ q, Issue.choice o.sel o.entry = .run q := ⟨q, eq⟩
    exact ⟨by omega, Nat.add_le_add high (Nat.add_le_add cap (show Answer.delay o.entry.response + 681 ≤ 690 by omega)), fun no => absurd yes no, ⟨fun _ => yes, fun _ => by omega⟩,
      fun _ => by omega⟩
  · obtain ⟨_, ticks, iffRun⟩ := a.decision.bounds.2 paid.room
    have short := mt iffRun.mp run
    have bound : o.span ≤ 405 := by unfold Repeat.Visit.span; omega
    obtain ⟨zero, delay⟩ := bypass run
    exact ⟨by omega, by omega, fun _ => by omega, ⟨fun _ => by omega, fun h => absurd h run⟩,
      fun h => absurd h run⟩

#print axioms price
end FormLang.Architecture.ServiceResidentWitnessElf.Resume
