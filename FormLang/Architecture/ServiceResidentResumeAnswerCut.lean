import FormLang.Architecture.ServiceResidentResumeView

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

theorem Work.answer_at {ram f nonce count x e a} (h : Work ram f nonce count x e a)
    (io : Repeat.Channels) (k : Nat) (le : k ≤ writing e) :
    ∃ p, Quiet k (.answer io (Answer.entry e.response a.result)) p ∧
      OnAnswer ram nonce e a io k p := by
  obtain ⟨s, left, right⟩ := h.publish.path.cut le
  obtain ⟨clean, fresh, bank, word, other, sanitized⟩ := h.safe k s left.run
  refine ⟨.answer io s, fun _ _ _ _ _ => answer left.run, s, rfl, left.run, ?_,
    clean, fresh, bank, word, other, sanitized, fun _ _ _ _ _ => answer right.run⟩
  intro lt
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt (Nat.sub_pos_of_lt lt))
  unfold writing at hn
  rw [hn] at right
  exact right.1

#print axioms Work.answer_at

end FormLang.Architecture.ServiceResidentWitnessElf.Resume
