import FormLang.Architecture.ServiceResidentRepeatPartial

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

theorem Blocked.position {ram origin f nonce n bank x cs es bad xs a k}
    (h : Blocked ram origin f nonce n bank x cs es bad xs a k) :
    n + xs.length = 2^64-1 ∧ xs.length < es.length ∧
    ∃ e tail sel kept, es.drop xs.length = e :: tail ∧ Overflow ram origin nonce kept e tail sel bad := by
  induction h with
  | stop _ _ _ overflow =>
      exact ⟨rfl, Nat.zero_lt_succ _, _, _, _, _, rfl, overflow⟩
  | hit _ _ _ _ _ ih =>
      obtain ⟨limit, shorter, pending⟩ := ih
      exact ⟨by rw [List.length_cons, ← Nat.add_assoc, Nat.add_right_comm]; exact limit,
        Nat.succ_lt_succ shorter, pending⟩

#print axioms Blocked.position

end FormLang.Architecture.ServiceResidentWitnessElf.Repeat
