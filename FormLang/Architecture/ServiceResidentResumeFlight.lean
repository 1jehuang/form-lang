import FormLang.Architecture.ServiceResidentResumeJump
import FormLang.Architecture.ServiceResidentResumeEdges
import FormLang.Architecture.ServiceResidentResumeReset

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
variable {origin : XSt} {ie : Bool} {u w : Status} {irq : Mask.Supply} {io : Repeat.Channels}

theorem Jump.stage_run {ram dev x e a q out result steps} (g : Jump ram dev x e a q out result steps) :
    drive origin ie u w irq (ServiceResidentStage.cost q.code.length) (.stage io (Transfer.entry a.charged)) =
      some (.stage io a.target) := by
  have p : Transfer.drive (ServiceResidentStage.cost q.code.length) (Transfer.entry a.charged) =
      some a.target := by
    have path := (g.call.path.replay g.call.text).2
    rw [← g.entry] at path
    exact path
  exact stage p

theorem Jump.after {ram dev x e a q out result steps} (g : Jump ram dev x e a q out result steps) :
    drive origin ie u w irq 4126 (returned io a.target.cpu out) =
      some (.answer io ⟨0x11ea01,a.result⟩) := by
  rw [g.restored]
  exact drive_reset (io := io) (old := a.target.cpu.m.mem) g.reset.path.drive

theorem Work.write {ram f nonce count x e a} (h : Work ram f nonce count x e a) :
    drive origin ie u w irq (writing e) (.answer io (Answer.entry e.response a.result)) =
      some (stop io a) :=
  answer h.publish.path.run

/-- Join an arbitrary preceding clock ending at this admission, not a
separate replay from the guards. The charged stage is executed once. -/
theorem Work.fly {ram f nonce count x e a} (h : Work ram f nonce count x e a) {m p}
    (front : drive origin ie u w irq m p = some (latch (.issue io ⟨Issue.target (Issue.choice x e),a.charged⟩))) :
    Flight ram origin ie u w irq (f count) x e a io p m := by
  by_cases run : ∃ q, Issue.choice x e = .run q
  · obtain ⟨q,eq⟩ := run
    obtain ⟨out,result,steps,g⟩ := h.jump eq
    rw [eq] at front
    have cut : drive origin ie u w irq m p = some (.stage io (Transfer.entry a.charged)) := front
    have after : drive origin ie u w irq 4126 (returned io a.target.cpu out) =
        some (.answer io (Answer.entry e.response a.result)) := by
      rw [(Answer.paid h.settled eq).1]; exact g.after
    exact .invoke g cut (link cut g.stage_run) after (link after h.write)
  · obtain ⟨dst,same,_⟩ := h.transfer.skipped run
    obtain ⟨skip,free,delay⟩ := Answer.skipped h.settled h.transfer run
    have early : Issue.target (Issue.choice x e) = 0x11e80a := by
      cases eq : Issue.choice x e with
      | run q => exact False.elim (run ⟨q,eq⟩)
      | _ => rfl
    rw [early] at front
    have cut : drive origin ie u w irq m p = some (.answer io (Answer.entry e.response a.result)) := by
      rw [skip,dst]; exact front
    have path := link cut h.write
    rw [writing,delay,Nat.zero_add] at path
    exact .bypass run free delay cut path

#print axioms Jump.stage_run
#print axioms Jump.after
#print axioms Work.write
#print axioms Work.fly

end FormLang.Architecture.ServiceResidentWitnessElf.Resume
