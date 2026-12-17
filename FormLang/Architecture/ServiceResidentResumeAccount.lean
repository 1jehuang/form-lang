import FormLang.Architecture.ServiceResidentResumeTotal
import FormLang.Architecture.ServiceResidentResumePrice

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

/-- Guest reference and fixed 64-bit projection charges from refill CALL through
exchange and cleanup, not a physical timing bound. -/
theorem Delivery.bounds (dly : Delivery (h := h) r u w irq m v o rep billIO last) :
    1527 ≤ o.span + bill o.entry + billIO ∧ o.span + bill o.entry + billIO ≤ 416051825 ∧
    (∀ s, last = .ack s → o.span + bill o.entry + billIO ≤ 416031297) ∧
    (∀ p, last = .post p → 21296 ≤ o.span + bill o.entry + billIO) := by
  obtain ⟨_, _, _, _, _, _, _, leg⟩ := dly.handoff
  obtain ⟨lo, hi, _⟩ := Resume.price leg dly.served
  obtain ⟨minIO, maxIO, ack, post⟩ := dly.exchange.bounds
  exact ⟨Nat.add_le_add lo minIO, Nat.add_le_add hi maxIO,
    fun s eq => Nat.add_le_add hi (ack s eq).2,
    fun p eq => Nat.add_le_add lo (post p eq).1⟩

#print axioms Delivery.bounds
end FormLang.Architecture.ServiceResidentWitnessElf.Resume
