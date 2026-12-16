import FormLang.Architecture.ServiceResidentIssueSettled

namespace FormLang.Architecture.ServiceResidentWitnessElf.Issue
open Backend.X64
open Dispatch.Low (touch)
open Scrub.Low (byte)
open Admission (account bankLayout)
open Gate (S)
open Packet (data Code)
open Controller

theorem Settled.atAck {ram f nonce n s t fs x e y w b j p m}
    (a : Settled ram f nonce n s t fs x e y w b j)
    (gp : Scheduler.Table x p (Scheduler.unmark m e.frame.owner)) (mask : x.r 13 = m) :
    Live ram nonce e.number t fs (publish b e.frame.owner) ∧
    Scheduler.Active (complete b e.frame.owner) p (Scheduler.unmark m e.frame.owner) := by
  obtain ⟨_,_,d⟩ := a.projected
  obtain ⟨sp,mr,owner,_⟩ := a.caller
  have c := a.clearSlot.keep
  have out := a.output
  have pending : Intake.Pending b (e.frame::fs) :=
    d.before.pending.transport (fun _ lo _ => a.post.slots _ lo)
  have mem (a : Nat) (ne : a ≠ 0x11b400) (away : a < 0x11c100 ∨ 0x11d1f0 ≤ a) :=
    (out.frame a ne).trans (c.frame a away)
  have regs (z : XSt) (i : Nat) : (Publish.advance z).r i = z.r i := rfl
  have stack : (publish b e.frame.owner).r RSP = b.r RSP := (regs _ _).trans (c.regs RSP)
  refine ⟨⟨stack.trans (sp.trans d.before.sp),a.post.reenter.transport stack ?_,
    out.bank,pending.pop.transport ?_,out.number,out.nonce,?_⟩,
    Scheduler.advance_active (gp.transport ?_) ?_ ?_⟩
  · intro a ha; exact mem _ (by omega) (by omega)
  · intro a lo _; exact out.frame _ (by omega)
  · exact a.fresh.transport fun a ha => mem a (by omega) (by omega)
  · intro i ha
    unfold Scheduler.GP at ha
    exact (mem i (by omega) (by omega)).trans (a.post.slots _ (by omega))
  · exact (regs _ _).trans ((c.regs _).trans (mr.trans mask))
  · exact (regs _ _).trans ((c.regs _).trans (owner.trans d.index))

#print axioms Settled.atAck

theorem Settled.next {ram f nonce n s t fs x e y w b j p m}
    (a : Settled ram f nonce n s t fs x e y w b j)
    (gp : Scheduler.Table x p (Scheduler.unmark m e.frame.owner)) (mask : x.r 13 = m) :
    Live ram nonce e.number t fs (complete b e.frame.owner) ∧
    Scheduler.Active (complete b e.frame.owner) p (Scheduler.unmark m e.frame.owner) := by
  have h := a.atAck gp mask
  exact ⟨h.1.transport (Scheduler.advance_frame _),h.2⟩

#print axioms Settled.next

end FormLang.Architecture.ServiceResidentWitnessElf.Issue
