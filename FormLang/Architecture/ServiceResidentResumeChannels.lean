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

/-- The same admitted refill accounts for the wire cursor and selected entry. -/
theorem Delivery.channels (dly : Delivery (h := h) r u w irq m v o rep billIO last) :
    v.sent = a.out ++ e.bytes h.nonce ++ Notify.payload e.number ∧
    ∃ b : Batch, v.rx = Echo.cursor a + 19 + (Submit.packets b.packets).length ∧
      a.first+66+(Submit.packets b.packets).length ≤ v.reads ∧
      (play (Repeat.snapshot e.frame.owner e.number bank) b).entries.head? = some o.entry ∧
      o.sel.r 13 = b.mask ∧ (o.sel.r 13).testBit o.entry.frame.owner = true := by
  obtain ⟨k, s, b, j, y, _, accepted, leg⟩ := dly.handoff
  obtain ⟨_, _, _, rx, sent, floor, _⟩ := accepted.state
  obtain ⟨reads, cursor, output⟩ := leg.loaded.scan.reads
  refine ⟨output.trans sent, b, ?_, ?_, leg.row, leg.pick.mask, ?_⟩
  · rw [cursor, rx]
  · rw [reads]
    exact Nat.le_trans (Nat.add_le_add_right floor _) leg.loaded.charge.1
  · rw [← leg.index]
    exact (Echo.picked leg.pick).2

#print axioms Delivery.channels
end FormLang.Architecture.ServiceResidentWitnessElf.Resume
