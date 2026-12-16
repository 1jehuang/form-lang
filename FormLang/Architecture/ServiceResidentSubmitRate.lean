import FormLang.Architecture.ServiceResidentSubmitLoaded

namespace FormLang.Architecture.ServiceResidentWitnessElf.Submit
open Backend.X64
open ServicePilotWirePoll (Status)
open Sys.KResident hiding store
open Enroll (S Core machine point)
open ServiceResidentPacked (store write base place)

/-- Projected instruction count for the fixed 64-bit submission path. -/
theorem Loaded.charge {ram x h b st d s j y v} (a : Loaded ram x h b st d s j y v)
    (ok : b.Valid h h.start) :
    153 ≤ price b s.reads j ∧ price b s.reads j ≤ 34560030455 ∧
    (price b s.reads j = 119 + work b.packets ↔ j = s.reads + (packets b.packets).length) := by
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
  obtain ⟨bytes, steps⟩ := bounds ok
  obtain ⟨lo, hi⟩ := a.samples
  unfold price
  omega

theorem Loaded.immediate {ram x h b d s j y v}
    (a : Loaded ram x h b (fun _ => 0x21) d s j y v)
    (w : Traffic.Walk (fun _ => 0x21) s.reads (Traffic.receive (packets b.packets)) j true
      (Traffic.receive (packets b.packets))) : price b s.reads j = 119 + work b.packets := by
  obtain ⟨k, env⟩ := Traffic.uniform (ServicePilotWirePoll.immediate 0) s.reads
    (Traffic.receive (packets b.packets))
  obtain ⟨run, _, hi⟩ := env.progress (by decide)
  rw [← (w.unique run).1, Traffic.budget_eq, Traffic.receive_fixed] at hi
  simp only [Traffic.receive, List.length_map, Nat.sub_zero] at hi
  have lo := a.samples.1
  unfold price
  omega

#print axioms Loaded.charge
#print axioms Loaded.immediate

end FormLang.Architecture.ServiceResidentWitnessElf.Submit
