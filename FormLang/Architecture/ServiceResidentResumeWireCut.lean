import FormLang.Architecture.ServiceResidentResumeTotal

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

/-- Every reached wire prefix resumes to the same endpoint. During wiping,
`y.base` is the frozen pre-wipe state, not the partially scrubbed memory. -/
theorem Delivery.wire_at (dly : Delivery (h := h) r u w irq m v o rep billIO last) {p}
    (path : wire origin ie u w irq k (stop (Repeat.channels v) rep) = some p) :
    k ≤ billIO ∧ (Refusal.Terminal p ↔ k = billIO) ∧
    (∃ y, Refusal.Cut origin rep.pub ie u w v.reads v.rx v.sent k (billIO-k) p y ∧
      Controller.Sanitized ram o.entry rep.pending y.base ∧ Admission.Holds rep.after y.base ∧
      ∃ i, i ≤ 35 ∧ y.sent = v.sent ++ (o.entry.bytes h.nonce).take i) ∧
    Refusal.run origin ie u w irq (billIO-k) p = some last := by
  obtain ⟨le, term, ⟨y, cut⟩, rest⟩ :=
    dly.exchange.cut (ie := ie) (irq := irq) (k := k) (b := p) dly.served.live.1 path
  exact ⟨le, term, ⟨y, cut, cut.clean dly.served.work.source⟩, rest⟩

#print axioms Delivery.wire_at
end FormLang.Architecture.ServiceResidentWitnessElf.Resume
