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
variable {ram : BootByteWalk.Bytes} {origin : XSt} {h : Header}
variable {i count : Nat} {bank : Bank} {s y v : S}
variable {u w : Status} {b : Batch} {m j k : Nat}
variable {f st d l ops x e a pub fs t n z} {c : Call} {irq : Mask.Supply}
variable {r : Notify.Row ram origin f h.nonce st d l ops x e c [] a pub bank fs t n z}
variable {o : Repeat.Visit}
variable {rep : Report} {ie : Bool} {billIO : Nat} {last : Refusal.State}

/-- The unscheduled ACK neither re-installs account words nor resets the
counter. The selected mask survives through publication and both ports. -/
theorem Work.post {ram f nonce count x e a} (h : Work ram f nonce count x e a) {origin u w i r out k z}
    (ex : Refusal.Exchange origin a.pub u w i r out k (.ack z)) (saved : Refusal.Anchor origin x) :
    Refusal.Armed origin (Echo.machine z) ∧ Controller.Sanitized ram e a.pending (Echo.machine z) ∧
    Admission.Holds a.after (Echo.machine z) ∧ counter (Echo.machine z) = counter a.pub ∧
    (Echo.machine z).r 15 = x.r 15 ∧ Transmit.Ports (Echo.machine z) := by
  have arm := Refusal.publication saved h.source
  have enabled := (Permit.publish h.publish).trans ((Permit.service h.settled.service).trans
    (Permit.issue h.settled.issue))
  cases ex with
  | accepted tx rx =>
    obtain ⟨clean,held,_,ports,_,mem⟩ := h.source.preserves tx.path
    obtain ⟨clean',held',_⟩ := rx.path.clean clean held
    refine ⟨(arm.tx tx.path).rx rx, clean', held', ?_, ?_, ?_, rx.port.trans ports.2⟩
    · exact (rx.path.frame.2.2.1 0x117018 (by unfold Echo.Scratch; decide)).trans
        (congrFun mem 0x117018)
    · change z.base.r 15 = _
      rw [rx.path.frame.2.1]
      have regs := tx.path.frame.2.2.2
      rw [Transmit.initial_machine] at regs
      exact (regs 15 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans enabled
    · change z.base.r 3 = _
      rw [rx.path.frame.2.1]
      exact ports.1

/-- A successful retry retains readiness in the resident projection. -/
theorem Delivery.post (dly : Delivery (h := h) r u w irq m v o rep billIO last) {q}
    (eq : last = .ack q) :
    Refusal.Armed origin (Echo.machine q) ∧ Controller.Sanitized ram o.entry rep.pending (Echo.machine q) ∧
    Admission.Holds rep.after (Echo.machine q) ∧ counter (Echo.machine q) ≤ o.entry.number ∧
    (Echo.machine q).r 15 = h.enabled ∧ Transmit.Ports (Echo.machine q) := by
  subst last
  obtain ⟨arm,clean,held,time,flag,ports⟩ :=
    dly.served.work.post dly.exchange dly.served.anchor.toAnchor
  exact ⟨arm,clean,held,time ▸ dly.served.timer.2,flag.trans dly.served.mask,ports⟩

#print axioms Work.post
#print axioms Delivery.post
end FormLang.Architecture.ServiceResidentWitnessElf.Resume
