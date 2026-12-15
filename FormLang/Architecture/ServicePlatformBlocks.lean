import FormLang.Architecture.PairedImage

namespace FormLang.Architecture.ServicePlatformBlocks
open PairedImage
open PairedProcedures (Role offset)

def fits (off n : Nat) : Prop :=
  (0x1000 ≤ off ∧ off+n ≤ 0x1db4) ∨ (0x18000 ≤ off ∧ off+n ≤ 0x18c39) ∨
  (0x19000 ≤ off ∧ off+n ≤ 0x191c2)

-- Reduce only the nine expected encoder outputs. Registration gives file
-- equality but no segment bounds, and the accounting encodings depend on
-- both tenant and operation. The byte proof below never reruns the encoder.
theorem segment (r : Role) {text : ByteArray}
    (emit : PairedProcedures.emit r = .ok text) : fits (offset r) text.size := by
  have check (s : Role) : fits (offset s) (match PairedProcedures.expected s with
      | .ok t => t.size | .error _ => 0) := by
    unfold fits
    cases s with
    | account i op => cases i <;> cases op <;> decide +kernel
    | _ => decide +kernel
  rw [PairedProcedures.exact_bytes] at emit
  simpa only [emit] using check r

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

private theorem fixedBounds : fixed.all covered = true := by decide +kernel

/-- Agreement on the loaded file windows preserves every certified block. -/
theorem transfer {b m : ByteArray} (cert : PairedImage.accept b = true)
    (windows : ∀ a z : Nat, a ≤ z →
      ((0x1000 ≤ a ∧ z ≤ 0x1db4) ∨ (0x2000 ≤ a ∧ z ≤ 0x18c39) ∨
       (0x19000 ≤ a ∧ z ≤ 0x191c2)) → m.extract a z = b.extract a z) :
    PairedImage.blocks.all (PairedImage.matchesBlock m) = true := by
  apply List.all_eq_true.mpr
  rintro ⟨a, src⟩ mem
  obtain ⟨bytes, rfl, nz, file⟩ := linked cert a src mem
  have fits : covered (a, .ok bytes) = true := by
    rcases List.mem_append.mp mem with gen | handwritten
    · obtain ⟨r, _, eq⟩ := List.mem_map.mp gen
      obtain ⟨rfl, expected⟩ := Prod.mk.inj eq
      have bound := segment r ((PairedProcedures.exact_bytes r).trans expected)
      unfold ServicePlatformBlocks.fits at bound
      simp only [covered, decide_eq_true_eq]
      omega
    · exact List.all_eq_true.mp fixedBounds _ handwritten
  simp only [covered, decide_eq_true_eq] at fits
  have ram := (windows a _ (Nat.le_add_right a bytes.size) fits).trans file
  simp [matchesBlock, nz, ram]

end FormLang.Architecture.ServicePlatformBlocks
