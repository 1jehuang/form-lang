import FormLang.Architecture.ServiceResidentRefillExecute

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

theorem recovery (p : Start ram origin h i count bank s) (bad : Submit.Rejected ram origin h u w s k y v) :
    Notify.Recovery origin u w y v ∧ s.reads < y.reads ∧ y.reads ≤ s.reads+4320000000 ∧
      s.rx ≤ y.rx ∧ y.rx < s.rx+4320 := by
  obtain ⟨_, _, _, fault, _, _, _, rx, _⟩ := bad.partialRow
  obtain ⟨lo, hi, size, _⟩ := fault.bound
  exact ⟨⟨bad.ret, bad.back, bad.mem, bad.ports.1, bad.ports.2.1, bad.ports.2.2,
    (bad.endAt (fun _ => none)).map, Submit.keep_mask (Refusal.mask_text p.code) bad.path.path,
    bad.pc⟩, lo, hi, by rw [rx]; exact Nat.le_add_right _ _, by rw [rx]; exact Nat.add_lt_add_left size _⟩

#print axioms recovery

end FormLang.Architecture.ServiceResidentWitnessElf.Refill
