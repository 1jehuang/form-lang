import FormLang.Architecture.ServiceResidentCirculateChain
import FormLang.Architecture.ServiceResidentCirculateWire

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

/-- An ACK fixes both cursors in the 64-bit resident projection. -/
theorem Attempt.walk (p : Attempt ram origin h f u w n s es row) {z} (ok : row.last = .ack z) :
    ServiceResident.Raw.Follows w row.io.rx (Traffic.receive (row.entry.ack h.nonce)) ∧
    Traffic.Walk u row.io.reads (Traffic.send (row.entry.bytes h.nonce) ++
      Traffic.receive (row.entry.ack h.nonce)) z.reads true
      (Traffic.send (row.entry.bytes h.nonce) ++ Traffic.receive (row.entry.ack h.nonce)) ∧
    z.rx = row.io.rx + 17 := by
  obtain ⟨src, j, l, send, recv⟩ := p.match_iff.mp ⟨z, ok⟩
  have ex := p.exchange
  rw [ok] at ex
  refine ⟨src, ?_, (p.job.observed ex).2.2.2.1⟩
  have endReads : z.reads = l := by
    generalize row.ticks = k at ex
    cases ex with
    | accepted tx rx =>
      have front := tx.walk
      rw [p.job.source.record] at front
      have back := rx.plan.accepted.2.2
      rw [Echo.ticket, (p.job.source.preserves tx.path).2.2.1, tx.reads,
        (front.unique send).1] at back
      exact rx.reads.trans (back.unique recv).1
  rw [endReads]
  exact send.append recv

#print axioms Attempt.walk
end FormLang.Architecture.ServiceResidentWitnessElf.Circulate
