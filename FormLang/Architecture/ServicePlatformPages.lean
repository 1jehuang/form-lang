import FormLang.Architecture.PairedImage

namespace FormLang.Architecture.ServicePlatformPages
open Sys.KBootPages

/-- Transfer the page and token checks to a file-offset snapshot of PT_LOAD. -/
theorem transfer {b m : ByteArray} (cert : PairedImage.accept b = true)
    (size : 0x18000 ≤ m.size)
    (word : ∀ a : Nat, 0x2000 ≤ a → a + 8 ≤ 0x18000 → le m a 8 = le b a 8) :
    accept m = true ∧ BootPair.check m = true ∧ ∀ t, jobCR3 m t = jobCR3 b t := by
  obtain ⟨pages, pair⟩ := Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp cert).1
  obtain ⟨tables, jobs⟩ := Bool.and_eq_true_iff.mp pages
  have same (t : Tenant) (l i : Nat) (hl : l ≤ 6) (hi : i < 512) :
      entry m (root t + l) i = entry b (root t + l) i := by
    have bound : root t ≤ 269 := by cases t <;> decide
    unfold entry
    apply word <;> omega
  have roots (t : Tenant) : jobCR3 m t = jobCR3 b t :=
    same t 6 1 (by decide) (by decide)
  refine ⟨Bool.and_eq_true_iff.mpr ⟨?_, ?_⟩, ?_, roots⟩
  · simp only [check, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
      List.mem_range, beq_iff_eq]
    refine ⟨size, ?_⟩
    intro t _ l hl i hi
    exact (same t l i (by omega) hi).trans (checked tables t l hl i hi)
  · simpa only [roots] using jobs
  · have tokens (i : Bool) (d : Nat) (hd : d ≤ 2) :
        BootPair.initialWord m (BootPair.slot i + d) = BootPair.initialWord b (BootPair.slot i + d) := by
      have bound : BootPair.slot i ≤ 0x113000 / 8 := by cases i <;> decide
      unfold BootPair.initialWord
      apply word <;> omega
    simp only [BootPair.check, List.all_eq_true] at pair ⊢
    intro i hi
    rw [tokens i 2 (by decide), show BootPair.initialWord m (BootPair.slot i) =
      BootPair.initialWord b (BootPair.slot i) from tokens i 0 (by decide)]
    exact pair i hi

end FormLang.Architecture.ServicePlatformPages
