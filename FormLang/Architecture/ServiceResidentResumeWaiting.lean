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

/-- An accepted publication preserves the scheduling table and consumes the pending head. -/
theorem Work.waiting {ram f nonce count x e a} (h : Work ram f nonce count x e a)
    {origin u w i r out k z}
    (ex : Refusal.Exchange origin a.pub u w i r out k (.ack z)) :
    (∀ i, Scheduler.GP i → (Echo.machine z).m.mem i = x.m.mem i) ∧
    (∀ gs, Intake.Pending x (e.frame :: gs) → Intake.Pending (Echo.machine z) gs) := by
  cases ex with
  | accepted sent rx =>
    have s := h.settled
    obtain ⟨_,_,tx,_⟩ := sent.path.frame
    rw [Transmit.initial_machine] at tx
    obtain ⟨_,_,ack,_⟩ := rx.path.frame
    have kept (i : Nat) (lo : 0x11c100 ≤ i) :=
      (ack i (by unfold Echo.Scratch; omega)).trans
        ((congrFun (tx.trans h.publish.memory) i).trans (s.output.frame i (by omega)))
    constructor
    · intro i hi
      unfold Scheduler.GP at hi
      exact (kept i (by omega)).trans
        ((s.clearSlot.keep.frame i (by omega)).trans (s.post.slots i (by omega)))
    · intro gs h
      have before : Intake.Pending a.result (e.frame :: gs) :=
        h.transport fun i lo _ => s.post.slots i lo
      exact before.pop.transport fun i lo _ => kept i lo

#print axioms Work.waiting
end FormLang.Architecture.ServiceResidentWitnessElf.Resume
