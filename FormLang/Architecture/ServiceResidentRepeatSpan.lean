import FormLang.Architecture.ServiceResidentRepeatLeg
import FormLang.Architecture.ServiceResidentRepeatBounds

namespace FormLang.Architecture.ServiceResidentWitnessElf.Repeat
open Backend.X64
open ServicePilotWirePoll (Status)
open Enroll (S machine)
open Packet (Code)
open Sys.KService (Bank)
open Sys.KResident (Header Batch Entry State play Store play_history)
open Sys.KReady.Progress (Call Round Drain drain_play maskFlag)
open ServicePilotRecurring (counter)
open ServicePilotLiveDecode (bytes)

/-- Selector and admission costs in the 64-bit resident projection. -/
theorem Leg.bounds {ram origin h i count bank s u w b j y v f o}
    (a : Leg ram origin h i count bank s u w b j y v f o) :
    (count < 2^64-1 → 73 ≤ o.span ∧ o.span ≤ 406 ∧
      (o.span = o.scan + 110 ↔ ∃ q, Issue.choice o.sel o.entry = .run q)) ∧
    (count = 2^64-1 → o.span = o.scan + 20536 ∧ 20592 ≤ o.span ∧ o.span ≤ 20832) ∧
    (o.span > 406 ↔ count = 2^64-1) := by
  have scan : 56 ≤ o.scan ∧ o.scan ≤ 296 := by
    have := a.lo
    have upper := a.hi
    unfold Visit.scan
    omega
  obtain ⟨top, normal⟩ := a.decision.bounds
  unfold Visit.span
  have fit : count ≤ 2^64-1 := by
    have d := a.decision
    generalize o.ticks = n, o.finish = t at d
    cases d with
    | ready _ lt _ _ _ => exact Nat.le_of_lt lt
    | exhausted _ eq _ _ _ _ => exact Nat.le_of_eq eq
  rcases Nat.eq_or_lt_of_le fit with eq | lt
  · have := top.mpr eq
    exact ⟨fun bad => (Nat.ne_of_lt bad eq).elim, by omega, by omega⟩
  · obtain ⟨lo, hi, run⟩ := normal lt
    rw [← run, Nat.add_left_cancel_iff]
    omega

#print axioms Leg.bounds

end FormLang.Architecture.ServiceResidentWitnessElf.Repeat
