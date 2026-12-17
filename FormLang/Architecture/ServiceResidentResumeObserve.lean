import FormLang.Architecture.ServiceResidentResumeStageCut
import FormLang.Architecture.ServiceResidentResumeAnswerCut
import FormLang.Architecture.ServiceResidentResumeResetCut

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
variable {origin : XSt} {ie : Bool} {u w : Status} {irq : Mask.Supply}
variable {io : Repeat.Channels} {k : Nat} {ph : Phase}

/-- Strict staging prefixes carry the live operand authorization. On entry
the checked callee and its matching guest event are already determined. -/
theorem Jump.before {ram dev x e a q out result steps} (g : Jump ram dev x e a q out result steps)
    (run : drive origin ie u w irq k (.stage io (Transfer.entry a.charged)) = some ph) :
    k ≤ ServiceResidentStage.cost q.code.length ∧ OnStage e a q io k ph := by
  have stop : Final (.stage io a.target) := Or.inl g.entry
  have le := (exact_time (g.stage_run (origin := origin) (ie := ie) (u := u) (w := w) (irq := irq))
    stop k).1.mp (by rw [run]; exact nofun)
  obtain ⟨_,path,view⟩ := g.stage_at io k le
  cases Option.some.inj (run.symm.trans (path origin ie u w irq))
  exact ⟨le,view⟩

theorem Work.writer {ram f nonce count x e a} (h : Work ram f nonce count x e a)
    (run : drive origin ie u w irq k (.answer io (Answer.entry e.response a.result)) = some ph) :
    k ≤ writing e ∧ OnAnswer ram nonce e a io k ph := by
  have endAt : Final (stop io a) := Or.inr rfl
  have le := (exact_time (h.write (origin := origin) (ie := ie) (u := u) (w := w) (irq := irq))
    endAt k).1.mp (by rw [run]; exact nofun)
  obtain ⟨_,path,view⟩ := h.answer_at io k le
  cases Option.some.inj (run.symm.trans (path origin ie u w irq))
  exact ⟨le,view⟩

/-- The second segment can only be resumed against the caller and guest
return in this event. There is no claim about arbitrary injected returns. -/
theorem Work.resumed {ram f nonce count x e a} (h : Work ram f nonce count x e a) {q out result steps}
    (g : Jump ram (f count) x e a q out result steps)
    (run : drive origin ie u w irq k (returned io a.target.cpu out) = some ph) :
    k ≤ 4126 + writing e ∧
    ((k ≤ 4126 ∧ OnReset a out result io k ph) ∨
      ∃ j, k = 4126+j ∧ OnAnswer ram nonce e a io j ph) ∧
    Quiet (4126 + writing e - k) ph (stop io a) := by
  have next : Quiet 4126 (returned io a.target.cpu out) (.answer io (Answer.entry e.response a.result)) := by
    rw [(Answer.paid h.settled g.paid).1]
    exact fun _ _ _ _ _ => g.after
  by_cases le : k ≤ 4126
  · obtain ⟨_,path,view⟩ := g.reset_at io k le
    cases Option.some.inj (run.symm.trans (path origin ie u w irq))
    refine ⟨by omega,.inl ⟨le,view⟩,?_⟩
    intro o flag st d f
    have endAt : Final (stop io a) := Or.inr rfl
    exact (exact_time (link (next o flag st d f) h.write) endAt k).2.2 _ (path o flag st d f)
  · obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_ge le)
    rw [drive_add,next origin ie u w irq] at run
    obtain ⟨le,view⟩ := h.writer (io := io) run
    refine ⟨by omega,.inr ⟨j,rfl,view⟩,?_⟩
    rw [Nat.add_sub_add_left]
    exact view.choose_spec.2.2.2.2.2.2.2.2.2

#print axioms Jump.before
#print axioms Work.writer
#print axioms Work.resumed

end FormLang.Architecture.ServiceResidentWitnessElf.Resume
