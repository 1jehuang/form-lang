import FormLang.Architecture.ServiceResidentResumeReady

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
variable {ram : BootByteWalk.Bytes} {origin : XSt} {h : Header}
variable {i count : Nat} {bank : Bank} {s y v : S}
variable {u w : Status} {b : Batch} {m j k : Nat}
variable {f st d l ops x e a pub fs t n z} {c : Call} {irq : Mask.Supply}
variable {r : Notify.Row ram origin f h.nonce st d l ops x e c [] a pub bank fs t n z}
variable {o : Repeat.Visit}
variable {rep : Report} {ie : Bool} {billIO : Nat} {last : Refusal.State}

open Echo (cleared update complement sh target destination) in
/-- The mask comes from the selected CPU. The wire phase needs no
independent slot-validity witness once it has actually accepted. -/
theorem Work.endpoint {ram f nonce count x e a} (h : Work ram f nonce count x e a) {origin u w i r out k z}
    (ex : Refusal.Exchange origin a.pub u w i r out k (.ack z)) (fit : x.r 13 < 2^16) :
    z.mask = Advance.remaining x e ∧
    z.pc = (if Advance.remaining x e = 0 then 0x11eb05 else 0x11e541) ∧
    z.sp = 0x11af90 ∧ z.bp = e.frame.owner ∧ z.r12 = 0x3f8 := by
  have small : e.frame.owner < 16 := h.publish.initial.small
  have sp : z.sp = 0x11af90 := (h.ready ex).sp
  have regs := h.publish.path.regs
  rw [Answer.entry_cpu] at regs
  cases ex with
  | @accepted _ _ out _ _ _ _ tx rx =>
    have frame := tx.path.frame.2.2.2
    rw [Transmit.initial_machine] at frame
    have mask : (Transmit.machine out).r 13 = x.r 13 := by
      refine Eq.trans (frame 13 ?_ ?_ ?_ ?_ ?_ ?_) ((regs 13 ?_ ?_ ?_ ?_).trans h.settled.caller.2.1) <;> decide
    have keep := (h.source.preserves tx.path).2.2.2
    have clear : (cleared (Echo.source (Transmit.machine out) out.sent)).mask =
        Scheduler.unmark (x.r 13) e.frame.owner := by
      change update ((Transmit.machine out).r 13) (complement (sh ((Transmit.machine out).r 5))) = _
      rw [mask, keep.2.1, Echo.change fit small]
    refine ⟨?_, ?_, sp,
      rx.owner.trans keep.2.1, rx.port.trans keep.1.2⟩
    · rw [rx.mask, ite_eq_left rfl, clear]
      rfl
    rw [rx.pc, target, ite_eq_left rfl, clear, destination,
      Nat.mod_eq_of_lt (Scheduler.unmark_bound fit e.frame.owner)]
    rfl

/-- Live ACK branch in the fixed 64-bit resident projection. -/
theorem Delivery.endpoint (dly : Delivery (h := h) r u w irq m v o rep billIO last) {q}
    (eq : last = .ack q) :
    (q.mask = Advance.remaining o.sel o.entry) ∧
    q.pc = (if Advance.remaining o.sel o.entry = 0 then 0x11eb05 else 0x11e541) ∧
    q.sp = 0x11af90 ∧ q.bp = o.entry.frame.owner ∧ q.r12 = 0x3f8 := by
  obtain ⟨_, _, _, _, _, _, _, leg⟩ := dly.handoff
  have fit : o.sel.r 13 < 2^16 := by
    rw [leg.pick.mask, leg.loaded.input.2.1]
    exact leg.loaded.start.fit
  subst last
  exact dly.served.work.endpoint dly.exchange fit

#print axioms Work.endpoint
#print axioms Delivery.endpoint
end FormLang.Architecture.ServiceResidentWitnessElf.Resume
