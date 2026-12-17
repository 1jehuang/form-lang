import FormLang.Architecture.ServiceResidentResumeServe
import FormLang.Architecture.ServiceResidentResumeCost
import FormLang.Architecture.ServiceResidentRepeat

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

/-- Fixed resident projection, including the guest reference charge. -/
theorem Work.limits {ram f nonce count x e a} (h : Work ram f nonce count x e a) :
    a.service = ServiceResident.billed e ∧ a.service ≤ 29817 ∧
    ((¬∃ q, Issue.choice x e = .run q) → a.service = 0 ∧ Answer.delay e.response = 0) ∧
    (∀ q, Issue.choice x e = .run q → 4141 ≤ a.service ∧
      (Answer.delay e.response = 6 ∨ Answer.delay e.response = 9)) := by
  have bounds : ∀ q, Issue.choice x e = .run q → 4141 ≤ a.service ∧ a.service ≤ 29817 := by
    intro q eq
    have small := (h.transfer.invoke q eq).2.paid.small
    obtain ⟨_, _, _, steps, _, _, _, _, _, _, time, cap⟩ := Resume.cost (h.guest q eq)
    rw [time]
    unfold ServiceResidentStage.cost ServiceResidentStage.copyCost
    split <;> omega
  refine ⟨h.settled.billed, ?_, fun no => (Answer.skipped h.settled h.transfer no).2,
    fun q eq => ⟨(bounds q eq).1, (Answer.paid h.settled eq).2⟩⟩
  by_cases run : ∃ q, Issue.choice x e = .run q
  · obtain ⟨q, eq⟩ := run
    exact (bounds q eq).2
  · rw [(Answer.skipped h.settled h.transfer run).2.1]
    exact Nat.zero_le _

#print axioms Work.limits

end FormLang.Architecture.ServiceResidentWitnessElf.Resume
