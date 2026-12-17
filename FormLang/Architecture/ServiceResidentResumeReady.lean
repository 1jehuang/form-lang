import FormLang.Architecture.ServiceResidentResumeDelivery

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

/-- Re-enter the fixed 64-bit resident projection after a live ACK. -/
theorem Work.ready {ram f nonce count x e a} (h : Work ram f nonce count x e a)
    {origin u w i r out k z} (ex : Refusal.Exchange origin a.pub u w i r out k (.ack z)) :
    Controller.Live ram nonce e.number a.after a.pending (Echo.machine z) := by
  cases ex with
  | accepted tx rx =>
    obtain ⟨safe, accounts, _⟩ := h.source.preserves tx.path
    obtain ⟨clean, held, _⟩ := rx.path.clean safe accounts
    obtain ⟨_, _, delivery⟩ := h.settled.projected
    obtain ⟨_, _, mem, frame⟩ := tx.path.frame
    rw [Transmit.initial_machine] at mem frame
    have regs := h.publish.path.regs
    rw [Answer.entry_cpu] at regs
    have caller := h.settled.caller.1.trans delivery.before.sp
    have sp : (Echo.machine z).r RSP = 0x11af90 := by
      refine rx.stack.trans ((frame RSP ?_ ?_ ?_ ?_ ?_ ?_).trans
        ((regs RSP ?_ ?_ ?_ ?_).trans caller)) <;> decide
    have keep (q : Nat) (hq : ¬ Echo.Scratch q) :
        (Echo.machine z).m.mem q = a.pub.m.mem q :=
      (rx.path.frame.2.2.1 q hq).trans (congrFun mem q)
    refine ⟨sp, ?_, held, clean.pending,
      (keep _ (by unfold Echo.Scratch; decide)).trans h.source.number,
      (keep _ (by unfold Echo.Scratch; decide)).trans h.source.session, clean.fresh⟩
    apply h.settled.post.reenter.transport (sp.trans caller.symm)
    intro q hq
    rw [keep q (by unfold Echo.Scratch; omega), h.publish.memory, Controller.publish,
      Publish.frame _ _ (by omega)]
    exact h.settled.clearSlot.keep.frame q (by omega)

#print axioms Work.ready

end FormLang.Architecture.ServiceResidentWitnessElf.Resume
