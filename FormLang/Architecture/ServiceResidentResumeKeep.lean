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

/-- A successful retry retains readiness in the resident projection. -/
theorem Delivery.post (dly : Delivery (h := h) r u w irq m v o rep billIO last) {q}
    (eq : last = .ack q) :
    Refusal.Armed origin (Echo.machine q) ∧ Controller.Sanitized ram o.entry rep.pending (Echo.machine q) ∧
    Admission.Holds rep.after (Echo.machine q) ∧ counter (Echo.machine q) ≤ o.entry.number ∧
    (Echo.machine q).r 15 = h.enabled ∧ Transmit.Ports (Echo.machine q) := by
  subst last
  obtain ⟨_, _, ⟨y, cut, clean, holds, _⟩, _⟩ := dly.wire_at (dly.execute false).2.1
  have seen := Option.some.inj cut.seen
  subst y
  have time : counter (Echo.machine q) = counter rep.pub :=
    cut.memory 0x117018 (by unfold Echo.Scratch; decide)
  obtain ⟨armed, enabled⟩ := dly.served.live
  cases dly.exchange with
  | accepted tx rx =>
    have ports := (dly.served.work.source.preserves tx.path).2.2.2.1
    refine ⟨(armed.tx tx.path).rx rx, clean, holds, time ▸ dly.served.timer.2,
      ?_, ?_, rx.port.trans ports.2⟩
    · change q.base.r 15 = _
      rw [rx.path.frame.2.1]
      have regs := tx.path.frame.2.2.2
      rw [Transmit.initial_machine] at regs
      exact (regs 15 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans enabled
    · change q.base.r 3 = _
      rw [rx.path.frame.2.1]
      exact ports.1

#print axioms Delivery.post
end FormLang.Architecture.ServiceResidentWitnessElf.Resume
