import FormLang.Architecture.PairedImage

namespace FormLang.Architecture.ServicePlatformBlocks
open PairedImage

-- Check just the extents of the certified inventory, not the compiler or image.
-- The two middle loads are contiguous in file offsets.
private def covered (entry : Block) : Bool :=
  match entry.2 with
  | .error _ => false
  | .ok bytes =>
    let a := entry.1
    let z := a + bytes.size
    decide ((0x1000 ≤ a ∧ z ≤ 0x1db4) ∨ (0x2000 ≤ a ∧ z ≤ 0x18c39) ∨
      (0x19000 ≤ a ∧ z ≤ 0x191c2))

private theorem bounds : blocks.all covered = true := by decide +kernel

/-- Agreement on the loaded file windows preserves every certified block. -/
theorem transfer {b m : ByteArray} (cert : PairedImage.accept b = true)
    (windows : ∀ a z : Nat, a ≤ z →
      ((0x1000 ≤ a ∧ z ≤ 0x1db4) ∨ (0x2000 ≤ a ∧ z ≤ 0x18c39) ∨
       (0x19000 ≤ a ∧ z ≤ 0x191c2)) → m.extract a z = b.extract a z) :
    PairedImage.blocks.all (PairedImage.matchesBlock m) = true := by
  apply List.all_eq_true.mpr
  rintro ⟨a, src⟩ mem
  obtain ⟨bytes, rfl, nz, file⟩ := linked cert a src mem
  have fits := List.all_eq_true.mp bounds _ mem
  simp only [covered, decide_eq_true_eq] at fits
  have ram := (windows a _ (Nat.le_add_right a bytes.size) fits).trans file
  simp [matchesBlock, nz, ram]

end FormLang.Architecture.ServicePlatformBlocks
