import FormLang.Architecture.ServiceResidentRingEnter
import FormLang.Sys.KResidentFraming

namespace FormLang.Architecture.ServiceResident.Abort
open ServiceResidentWitnessElf ServiceResidentWitnessElf.Scheduler
open ServiceResidentImage (offset)

/-- The linked intake checks and the later MOV R14D, ECX, not a reachability claim. -/
theorem siteMask :
    (resident.extract (offset 0x11e4a6) (offset 0x11e4c0) == maskBytes &&
     resident.extract (offset 0x11e53e) (offset 0x11e541) == (⟨#[0x41,0x89,0xce]⟩ : ByteArray)) = true := by
  simp only [Bool.and_eq_true, checked_slice]
  decide +kernel

/-- NOT ECX then AND ECX, EBP. Truncating EBP also discards all high XOR bits. -/
def seed (enabled mask : Nat) : Nat := (enabled ^^^ (2^32 - 1)) &&& (mask % 2^32)

theorem zero {h s b} (ok : Sys.KResident.Batch.Valid h s b) : seed h.enabled b.mask = 0 := by
  have small : b.mask < 2^32 := Nat.lt_trans ok.maskFits (by decide)
  unfold seed
  rw [Nat.mod_eq_of_lt small]
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases bit : b.mask.testBit i = true
  · have lo : i < 32 := by
      apply Nat.lt_of_not_ge
      intro hi
      have off := Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le small
        (Nat.pow_le_pow_right (by decide) hi))
      simp [bit] at off
    have on := congrArg (fun m => m.testBit i) ok.subset
    simp [Nat.testBit_and, bit] at on
    rw [Nat.testBit_and, Nat.testBit_xor, Nat.testBit_two_pow_sub_one]
    simp [lo, on]
  · simp [Nat.testBit_and, bit]

#print axioms siteMask
#print axioms zero
end FormLang.Architecture.ServiceResident.Abort
