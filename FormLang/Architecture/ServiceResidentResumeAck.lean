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
variable {rep : Report} {ie : Bool} {billIO : Nat} {last : Refusal.State}

/-- Exact acceptance in the fixed 64-bit resident projection. -/
theorem Delivery.matches (dly : Delivery (h := h) r u w irq m v o rep billIO last) :
    (∃ s, last = .ack s) ↔
      ServiceResident.Raw.Follows w v.rx (Traffic.receive (o.entry.ack h.nonce)) ∧
      ∃ j l, Traffic.Walk u v.reads (Traffic.send (o.entry.bytes h.nonce)) j true (Traffic.send (o.entry.bytes h.nonce)) ∧
        Traffic.Walk u j (Traffic.receive (o.entry.ack h.nonce)) l true (Traffic.receive (o.entry.ack h.nonce)) := by
  have src := dly.served.work.source
  rw [dly.exchange.matches dly.served.anchor.toAnchor src, src.record]

theorem Delivery.sent (dly : Delivery (h := h) r u w irq m v o rep billIO last) {s}
    (eq : last = .ack s) :
    s.sent = v.sent ++ o.entry.bytes h.nonce ∧ s.rx = v.rx + 17 ∧ s.bp = o.entry.frame.owner := by
  have src := dly.served.work.source
  have ex := dly.exchange
  rw [eq] at ex
  cases ex with
  | accepted tx rx =>
    refine ⟨rx.path.frame.1.trans ?_, rx.rx.trans rx.plan.time.1,
      rx.owner.trans (src.preserves tx.path).2.2.2.2.1⟩
    rw [← src.record]
    exact tx.result.2.2.1.mpr rfl

#print axioms Delivery.matches
#print axioms Delivery.sent

end FormLang.Architecture.ServiceResidentWitnessElf.Resume
