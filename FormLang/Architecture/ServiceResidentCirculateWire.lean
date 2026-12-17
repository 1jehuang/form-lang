import FormLang.Architecture.ServiceResidentCirculateChain
import FormLang.Architecture.ServiceResidentCirculateFrame

namespace FormLang.Architecture.ServiceResidentWitnessElf.Circulate
open Backend.X64
open ServicePilotWirePoll (Status)
open Enroll (S machine)
open Packet (Code)
open Sys.KService (Bank)
open Sys.KResident (Header Batch Entry State play Store History play_history)
open Sys.KReady.Progress (Call Round Drain Fragment Invocation drain_play maskFlag)
open ServicePilotRecurring (counter)
open ServicePilotLiveDecode (bytes)
open Sys.KService (Request)
open Sys.KServiceSession (Frame)
open Repeat (Channels)
open Resume (Work Report)

variable {ram : BootByteWalk.Bytes} {origin : XSt} {h : Header} {f : Controller.Inputs}
variable {n j m ptr : Nat} {s t : Bank} {x y : XSt} {e : Entry} {es : List Entry}
variable {first : Bool} {u w : Status} {io : Channels} {c last : Call} {cs : List Call}
variable {rows : List Row} {row : Row} {out : End}

/-- During a wipe, `y.base` is the frozen wipe input, not the partially wiped CPU. -/
theorem Attempt.wire_at (p : Attempt ram origin h f u w n s es row) {ie irq k q}
    (path : Resume.wire origin ie u w irq k (Resume.stop row.io row.report) = some q) :
    k ≤ row.ticks ∧ (Refusal.Terminal q ↔ k = row.ticks) ∧
    (∃ y, Refusal.Cut origin row.report.pub ie u w row.io.reads row.io.rx row.io.sent k (row.ticks-k) q y ∧
      Controller.Sanitized ram row.entry (es.map Entry.frame) y.base ∧ Admission.Holds row.report.after y.base ∧
      ∃ i, i ≤ 35 ∧ y.sent = row.io.sent ++ (row.entry.bytes h.nonce).take i) ∧
    Refusal.run origin ie u w irq (row.ticks-k) q = some row.last := by
  have anchor := (p.before.picked p.scan.pick).armed.toAnchor
  obtain ⟨le, term, ⟨y, cut⟩, rest⟩ :=
    p.exchange.cut (ie := ie) (irq := irq) (k := k) (b := q)
      (Refusal.publication anchor p.job.source) path
  refine ⟨le, term, ⟨y, cut, ?_⟩, rest⟩
  rw [← p.pending]
  exact cut.clean p.job.source

/-- Exact ACK criterion in the fixed 64-bit resident projection. -/
theorem Attempt.match_iff (p : Attempt ram origin h f u w n s es row) :
    (∃ z, row.last = .ack z) ↔
      ServiceResident.Raw.Follows w row.io.rx (Traffic.receive (row.entry.ack h.nonce)) ∧
      ∃ j l, Traffic.Walk u row.io.reads (Traffic.send (row.entry.bytes h.nonce)) j true
        (Traffic.send (row.entry.bytes h.nonce)) ∧
        Traffic.Walk u j (Traffic.receive (row.entry.ack h.nonce)) l true
          (Traffic.receive (row.entry.ack h.nonce)) := by
  rw [p.exchange.matches (p.before.picked p.scan.pick).armed.toAnchor p.job.source, p.job.source.record]

#print axioms Attempt.wire_at
#print axioms Attempt.match_iff
end FormLang.Architecture.ServiceResidentWitnessElf.Circulate
