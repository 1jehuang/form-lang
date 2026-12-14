import FormLang.Levenshtein.Unary

namespace FormLang.MatrixCell

open MyersUnary

/-- One byte comparison, two minima and two additions. -/
def cell (x y : UInt8) (u l d : Nat) : Nat :=
  min (1 + min u l) (d + if x = y then 0 else 1)

theorem factor (u l d mismatch : Nat) :
    min (1 + u) (min (1 + l) (d + mismatch)) =
      min (1 + min u l) (d + mismatch) := by omega

theorem distance_cell (x y : UInt8) (xs ys : List UInt8) :
    distance (x :: xs) (y :: ys) =
      cell x y (distance xs (y :: ys)) (distance (x :: xs) ys) (distance xs ys) := by
  rw [distance, Nat.add_comm (if x = y then 0 else 1), factor]
  rfl

/-- Both sums fit even before the final minimum. -/
theorem bounds (x y : UInt8) {u l d : Nat} (hu : u ≤ 1500) (hl : l ≤ 1500) (hd : d ≤ 1500) :
    1 + min u l ≤ 1501 ∧ d + (if x = y then 0 else 1) ≤ 1501 ∧ 1501 < 2^16 := by
  split <;> omega

def cell16 (x y : UInt8) (u l d : UInt16) : UInt16 :=
  min (1 + min u l) (d + if x = y then 0 else 1)

private theorem min_nat (a b : UInt16) : (min a b).toNat = min a.toNat b.toNat := by
  simp only [UInt16.min_def, UInt16.le_iff_toNat_le]
  split
  · exact (Nat.min_eq_left ‹_›).symm
  · exact (Nat.min_eq_right (by omega)).symm

theorem cell16_exact (x y : UInt8) (u l d : UInt16)
    (hu : u.toNat ≤ 1500) (hl : l.toNat ≤ 1500) (hd : d.toNat ≤ 1500) :
    (cell16 x y u l d).toNat = cell x y u.toNat l.toNat d.toNat := by
  obtain ⟨ha, hb, hc⟩ := bounds x y hu hl hd
  simp only [cell16, cell, min_nat, UInt16.toNat_add, UInt16.toNat_one]
  split <;> simp only [UInt16.toNat_zero, UInt16.toNat_one] <;>
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]

end FormLang.MatrixCell
