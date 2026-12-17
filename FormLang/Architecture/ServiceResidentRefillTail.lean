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

theorem tail (p : Start ram origin h i count bank s) (bad : Submit.Rejected ram origin h u w s k y v)
    (ie : Bool) (le : j ≤ 20532) :
    ∃ t q, Slice origin ie u w s (k+j) (20532-j) t q := by
  obtain ⟨recov, lo, hi, first, last⟩ := recovery p bad
  obtain ⟨q, t, seen, rd, rx, sent, mem, clean, run⟩ := wipe recov ie le
  refine ⟨t, q, seen, by rw [rd]; exact ⟨Nat.le_of_lt lo, hi⟩, by rw [rx]; exact ⟨first, Nat.le_of_lt last⟩,
    sent.trans bad.quiet, ?_, clean, ?_⟩
  · intro a ha
    rw [mem]
    exact bad.path.path.keep a ha
  · intro u' w' g reads data
    rw [rd] at reads
    rw [rx] at data
    rw [Relay.cpu_add, replay bad.path.path origin ie u' w' g reads data]
    exact run u' w' g

#print axioms tail

end FormLang.Architecture.ServiceResidentWitnessElf.Refill
