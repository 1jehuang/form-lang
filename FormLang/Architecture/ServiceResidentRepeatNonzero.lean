import FormLang.Architecture.ServiceResidentRepeatBatch

namespace FormLang.Architecture.ServiceResidentWitnessElf.Repeat
open Backend.X64
open ServicePilotWirePoll (Status)
open Enroll (S machine)
open Packet (Code)
open Sys.KService (Bank)
open Sys.KResident (Header Batch Entry State play Store play_history)
open Sys.KReady.Progress (Call Round Drain drain_play maskFlag)
open ServicePilotRecurring (counter)
open ServicePilotLiveDecode (bytes)

variable {ram : BootByteWalk.Bytes} {origin : XSt} {h : Header}
variable {i count : Nat} {bank : Bank} {s y v : S}
variable {u w : Status} {b : Batch} {m j k : Nat}
variable {f st d l ops x e a pub fs t n z} {c : Call} {irq : Mask.Supply}
variable {r : Notify.Row ram origin f h.nonce st d l ops x e c [] a pub bank fs t n z}

theorem fit (p : Permit.Accepted r h.enabled u w irq k s) : e.number < 2^64 := by
  clear p -- The row itself already witnesses the bound.
  obtain ⟨_, _, _, _, _, _, _, _, settled, _⟩ := r.visit.receipt.sent.origin.path
  obtain ⟨_, _, delivery⟩ := settled.projected
  exact delivery.limit

theorem zero (read : Refill.Loaded ram origin h i count bank s u w b j y v) :
    (machine y).r 14 = 0 := by
  obtain ⟨core, ax, dx, z, f, sp, rfl, _⟩ := read.scan.link
  rfl

#print axioms fit
#print axioms zero
end FormLang.Architecture.ServiceResidentWitnessElf.Repeat
