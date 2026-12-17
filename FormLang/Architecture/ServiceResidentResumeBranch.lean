import FormLang.Architecture.ServiceResidentResumeTotal
import FormLang.Architecture.ServiceResidentResumeWireCut
import FormLang.Architecture.ServiceResidentResumeAck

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

open Echo (cleared source update complement sh target destination) in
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
  have small : o.entry.frame.owner < 16 := leg.index ▸ leg.pick.slot
  have work := dly.served.work
  have regs := work.publish.path.regs
  rw [Answer.entry_cpu] at regs
  have ex := dly.exchange
  rw [eq] at ex
  cases ex with
  | @accepted _ _ out _ _ _ _ tx rx =>
    have frame := tx.path.frame.2.2.2
    rw [Transmit.initial_machine] at frame
    have mask : (Transmit.machine out).r 13 = o.sel.r 13 := by
      refine Eq.trans (frame 13 ?_ ?_ ?_ ?_ ?_ ?_) ((regs 13 ?_ ?_ ?_ ?_).trans work.settled.caller.2.1) <;> decide
    have sp : (Transmit.machine out).r RSP = 0x11af90 := by
      refine Eq.trans (frame RSP ?_ ?_ ?_ ?_ ?_ ?_) ((regs RSP ?_ ?_ ?_ ?_).trans
        (work.settled.caller.1.trans dly.served.anchor.sp)) <;> decide
    have keep := (work.source.preserves tx.path).2.2.2
    have clear : (cleared (source (Transmit.machine out) out.sent)).mask =
        Scheduler.unmark (o.sel.r 13) o.entry.frame.owner := by
      change update ((Transmit.machine out).r 13) (complement (sh ((Transmit.machine out).r 5))) = _
      rw [mask, keep.2.1, Echo.change fit small]
    refine ⟨?_, ?_, rx.stack.trans sp,
      (dly.sent eq).2.2, rx.port.trans keep.1.2⟩
    · rw [rx.mask, ite_eq_left rfl, clear]
      rfl
    rw [rx.pc, target, ite_eq_left rfl, clear, destination,
      Nat.mod_eq_of_lt (Scheduler.unmark_bound fit o.entry.frame.owner)]
    rfl

#print axioms Delivery.endpoint
end FormLang.Architecture.ServiceResidentWitnessElf.Resume
