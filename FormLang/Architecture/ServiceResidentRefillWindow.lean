import FormLang.Architecture.ServiceResidentRefillReplay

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
variable {z : Done.State} {ie : Bool} {irq : Mask.Supply}

theorem window (p : Submit.Window u w m s v)
    (rd : v.reads ≤ s.reads+4320000000) (rx : v.rx ≤ s.rx+4320)
    (origin : XSt) (ie : Bool) (left : Nat) (le : j ≤ m) :
    ∃ q, Slice origin ie u w s j left (.active q) q := by
  obtain ⟨q, _, path, _, mem, lo, hi, first, last, sent, _⟩ := p.cuts j le
  exact ⟨q, rfl, ⟨lo, Nat.le_trans hi rd⟩, ⟨first, Nat.le_trans last rx⟩, sent, mem, trivial,
    replay path origin ie⟩

theorem Loaded.window (p : Loaded ram origin h i count bank s u w b j y v) (ie : Bool)
    (le : k ≤ Submit.price b s.reads j) :
    ∃ t q, Slice origin ie u w s k (Submit.price b s.reads j-k) t q := by
  have size := (Submit.bounds p.input.1).1
  have cap := p.charge.2.1
  obtain ⟨reads, rx, _⟩ := p.scan.reads
  obtain ⟨q, slice⟩ := Refill.window p.scan.path (by omega) (by omega) origin ie
    (Submit.price b s.reads j-k) le
  exact ⟨.active q, q, slice⟩

#print axioms window
#print axioms Loaded.window

end FormLang.Architecture.ServiceResidentWitnessElf.Refill
