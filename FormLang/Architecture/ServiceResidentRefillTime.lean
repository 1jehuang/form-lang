import FormLang.Architecture.ServiceResidentRefillExecute
import FormLang.Architecture.ServiceResidentRefillRate

namespace FormLang.Architecture.ServiceResidentWitnessElf.Refill
open Backend.X64
open ServicePilotWirePoll (Status)
open Enroll (S Core machine point)
open Packet (Code)
open Sys.KResident (Header Batch Entry)
open Sys.KReady.Progress (Call Round)
open ServicePilotLiveDecode (bytes)
variable {ram : BootByteWalk.Bytes} {origin : XSt} {h : Header}
variable {i count : Nat} {bank : Sys.KService.Bank} {s y v : S}
variable {u w : Status} {b : Batch} {m j k : Nat}
variable {f st d l ops x e a pub fs t n z} {c : Call} {irq : Mask.Supply}
variable {r : Notify.Row ram origin f h.nonce st d l ops x e c [] a pub bank fs t n z}
variable {ph : Phase} {ie : Bool}

private theorem upper {start mid stop len work k : Nat}
    (a : start+66 ≤ mid) (b : mid+len ≤ stop) (high : k ≤ 8*(mid-start)+774)
    (cap : work ≤ 64896) :
    k + (119 + work + 8*(stop-mid-len)) ≤ 8*(stop-start)+65789 := by
  have room : stop-mid-len ≤ stop-mid := Nat.sub_le _ _
  omega

private theorem earliest {start mid stop len k ticks work : Nat}
    (a : start+66 ≤ mid) (b : mid+len ≤ stop) (lo : 1268 ≤ k) (floor : work ≤ ticks)
    (first : k = 1268 ↔ mid = start+66) (next : ticks = work ↔ stop = mid+len) :
    (k+ticks = 1268+work ↔ stop = start+66+len) := by
  have sum : k+ticks = 1268+work ↔ k = 1268 ∧ ticks = work := by omega
  rw [sum, first, next]
  omega

/-- Publication through successful refill in the fixed 64-bit resident projection. -/
theorem price (p : Permit.Accepted r h.enabled u w irq k s)
    (read : Loaded ram origin h e.frame.owner e.number bank s u w b j y v) :
    1268 + (119+Submit.work b.packets) ≤ k + Submit.price b s.reads j ∧
    1421 ≤ k + Submit.price b s.reads j ∧
    k + Submit.price b s.reads j ≤ 8*(j-a.first)+65789 ∧
    (k + Submit.price b s.reads j = 1268 + (119+Submit.work b.packets) ↔
      j = a.first+66+(Submit.packets b.packets).length) := by
  obtain ⟨start, low, high, sharp, _⟩ := p.price
  obtain ⟨finish, _, floor, _, cheap⟩ := read.charge
  have first : 119+Submit.work b.packets ≤ Submit.price b s.reads j := Nat.le_add_right _ _
  exact ⟨Nat.add_le_add low first, Nat.add_le_add low floor,
    upper start finish high (Submit.bounds read.input.1).2,
    earliest start finish low first sharp cheap⟩

#print axioms price
end FormLang.Architecture.ServiceResidentWitnessElf.Refill
