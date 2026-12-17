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
open Sys.KReady.Progress (maskOrder)

theorem head {r : Round} (read : Refill.Loaded ram origin h i count bank s u w b j y v)
    (drain : Drain 16 64 i (maskFlag b.mask) r.hits r.last) :
    ∃ c cs, r.hits = c :: cs ∧ maskOrder i b.mask = c.owner :: cs.map Call.owner ∧
      c.owner ∈ Sys.KResident.owners h.enabled ∧ 1 ≤ c.probes ∧ c.probes ≤ 16 ∧
      c.owner = (i+c.probes)%16 := by
  have cursor := read.start.cursor
  have mask : Sys.KReady.Progress.BatchMask b.mask := by
    rw [read.input.2.1]
    exact ⟨read.start.nonempty, read.start.fit⟩
  obtain ⟨ordered, _, nonempty, _⟩ := Sys.KReady.Progress.mask_drain (r := r) cursor mask drain
  cases eq : r.hits with
  | nil => exact (nonempty eq).elim
  | cons c cs =>
    change r.hits.map Call.owner = maskOrder i b.mask at ordered
    rw [eq] at ordered drain
    cases drain.1 with
    | step invocation hit _ =>
      obtain ⟨lo, hi, owner⟩ := Advance.scan ⟨i, cursor, rfl⟩ invocation hit
      refine ⟨c, cs, rfl, ordered.symm, ?_, lo, hi, owner i cursor rfl⟩
      have mem : c.owner ∈ maskOrder i b.mask := by rw [← ordered]; exact List.mem_cons_self
      obtain ⟨bound, bit⟩ := (Sys.KReady.Progress.maskOrder_mem cursor).mp mem
      have enabled := congrArg (fun m => m.testBit c.owner) read.input.1.subset
      simp [Nat.testBit_and, bit] at enabled
      exact List.mem_filter.mpr ⟨List.mem_range.mpr bound,
        bne_iff_ne.mpr (Sys.KReady.Progress.maskFlag_ne.mpr enabled)⟩

#print axioms head

end FormLang.Architecture.ServiceResidentWitnessElf.Repeat
