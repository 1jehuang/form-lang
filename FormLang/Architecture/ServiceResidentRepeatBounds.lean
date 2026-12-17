import FormLang.Architecture.ServiceResidentRepeatDecision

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

/-- Fixed 64-bit resident instruction counts after the selector guard. -/
theorem Decision.bounds {ram origin f nonce i count bank v sel e last xs u w n t}
    (h : Decision ram origin f nonce i count bank v sel e last xs u w n t) :
    (n = 20536 ↔ count = 2^64-1) ∧ (count < 2^64-1 →
      17 ≤ n ∧ n ≤ 110 ∧ (n = 110 ↔ ∃ q, Issue.choice sel e = .run q)) := by
  cases h with
  | ready _ lt _ _ d =>
    obtain ⟨lo, hi, full⟩ := Issue.duration d.issue
    rw [← full]
    unfold Issue.elapsed at lo hi ⊢
    unfold toll
    omega
  | exhausted _ top _ _ _ _ =>
    exact ⟨iff_of_true rfl top, fun lt => False.elim ((Nat.ne_of_lt lt) top)⟩

#print axioms Decision.bounds

end FormLang.Architecture.ServiceResidentWitnessElf.Repeat
