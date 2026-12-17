import FormLang.Architecture.ServiceResidentResumeServe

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

/-- Publication retains refusal readiness and the enabled mask. -/
theorem Served.live {ram origin f h bank count v o a} (s : Served ram origin f h bank count v o a) :
    Refusal.Armed origin a.pub ∧ a.pub.r 15 = h.enabled := by
  have d := s.work.settled
  exact ⟨Refusal.publication s.anchor.toAnchor s.work.source,
    (Permit.publish s.work.publish).trans ((Permit.service d.service).trans
      ((Permit.issue d.issue).trans s.mask))⟩

theorem Work.keep {ram f nonce count x e a} (h : Work ram f nonce count x e a)
    (obj : Reclaim.Object x.m.mem) (lit : Renew.Literal x.m.mem) (mark : Notify.Marker x.m.mem)
    (idle : x.m.mem 0x109000 = 0) : Reclaim.Object a.pub.m.mem ∧ Renew.Literal a.pub.m.mem ∧
    Notify.Marker a.pub.m.mem ∧ a.pub.m.mem 0x109000 = 0 := by
  rw [h.publish.memory]
  have same := Renew.published_low h.settled
  exact ⟨obj.keep same, lit.keep same, mark.keep (same _ (by decide)),
    Notify.published_idle idle h.settled⟩

#print axioms Served.live
#print axioms Work.keep

end FormLang.Architecture.ServiceResidentWitnessElf.Resume
