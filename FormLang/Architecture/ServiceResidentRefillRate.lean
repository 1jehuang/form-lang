import FormLang.Architecture.ServiceResidentRefillDefs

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
open Submit (packets price work)
open Sys.KResident (play play_frames)
/-- Fixed 64-bit resident projection. -/
theorem Loaded.charge (p : Loaded ram origin h i count bank s u w b j y v) :
    s.reads+(packets b.packets).length ≤ j ∧ j-s.reads ≤ 1000000*(packets b.packets).length ∧
    153 ≤ price b s.reads j ∧ price b s.reads j ≤ 34560030455 ∧
    (price b s.reads j = 119 + work b.packets ↔ j = s.reads + (packets b.packets).length) := by
  have ok := p.input.1
  have ne : (play h.start b).entries ≠ [] := by
    intro empty
    have frames := play_frames h.start b
    rw [empty] at frames
    apply Sys.KReady.Progress.BatchMask.nonempty ⟨ok.nonempty,ok.maskFits⟩
      (show h.start.cursor < 16 by change 15 < 16; decide)
    simpa [Batch.frames, Batch.order] using frames.symm
  have pos := List.length_pos_iff.mpr ne
  rw [(Traffic.batch_exact ok).entries] at pos
  have floor : 34 ≤ work b.packets := by
    cases eq : b.packets with
    | nil => simp [eq] at pos
    | cons p ps =>
      rw [work]
      omega
  obtain ⟨bytes, steps⟩ := Submit.bounds ok
  obtain ⟨lo, hi⟩ := Submit.count p.input.2.2.1
  unfold price
  omega
#print axioms Loaded.charge
end FormLang.Architecture.ServiceResidentWitnessElf.Refill
