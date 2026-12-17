import FormLang.Architecture.ServiceResidentRefusal

/-! Successful ACK transport in the fixed 64-bit resident projection. -/
namespace FormLang.Architecture.ServiceResidentWitnessElf.Advance
open Backend.X64
open ServicePilotLiveDecode (bytes)
open ServicePilotWirePoll (Status)
open ServiceResidentWipe
open Sys.KResident (Entry)
open Packet (Code)
open Sys.KReady.Progress (Call Invocation maskFlag Fragment Round)
open Sys.Kernel (CUR)

variable {ram f nonce st d j ops x e a v bank fs t n z}

private theorem memory (p : Echo.Receipt ram f nonce st d j ops x e a v bank fs t n z) :
    (∀ i, Scheduler.GP i → (Echo.machine z).m.mem i = x.m.mem i) ∧
    (∀ gs, Intake.Pending x (e.frame :: gs) → Intake.Pending (Echo.machine z) gs) := by
  obtain ⟨_,_,_,_,_,b,_,_,s,_,_,_,pub,_⟩ := p.sent.origin.path
  obtain ⟨_,_,tx,_⟩ := p.sent.path.frame
  rw [Transmit.initial_machine] at tx
  obtain ⟨_,_,_,ack,_⟩ := p.safe p.ack.path.run
  have kept (i : Nat) (lo : 0x11c100 ≤ i) :=
    (ack i (by unfold Echo.Scratch; omega)).trans
      ((congrFun (tx.trans pub.memory) i).trans (s.output.frame i (by omega)))
  constructor
  · intro i hi
    unfold Scheduler.GP at hi
    exact (kept i (by omega)).trans
      ((s.clearSlot.keep.frame i (by omega)).trans (s.post.slots i (by omega)))
  · intro gs h
    have before : Intake.Pending b (e.frame :: gs) :=
      h.transport fun i lo _ => s.post.slots i lo
    exact before.pop.transport fun i lo _ => kept i lo

theorem active (p : Echo.Receipt ram f nonce st d j ops x e a v bank fs t n z) {ptr}
    (h : Scheduler.Table x ptr (Scheduler.unmark (x.r 13) e.frame.owner)) :
    Scheduler.Active (Echo.machine z) ptr (Scheduler.unmark (x.r 13) e.frame.owner) :=
  ⟨h.transport (memory p).1, p.endpoint.1⟩

theorem pending (p : Echo.Receipt ram f nonce st d j ops x e a v bank fs t n z) {gs}
    (h : Intake.Pending x (e.frame :: gs)) : Intake.Pending (Echo.machine z) gs :=
  (memory p).2 gs h

#print axioms active
#print axioms pending
end FormLang.Architecture.ServiceResidentWitnessElf.Advance
