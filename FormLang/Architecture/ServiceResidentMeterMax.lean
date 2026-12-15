import FormLang.Backend.X64GuestMeter

namespace FormLang.Architecture.ServiceResident
open FormLang.Backend.X64

/-- Only a nonwrapping decrement can avoid losing at least four instructions. -/
private theorem meter_gap (a : Nat) (xs : List UInt8) (short : a < xs.length) :
    Guest.meter a xs + 4 ≤ 45 * xs.length := by
  induction xs generalizing a with
  | nil => simp at short
  | cons x xs ih =>
    rw [List.length_cons] at short
    rw [Guest.meter, List.length_cons]
    have := Guest.meter_bound a xs
    have := Guest.meter_bound 0 xs
    have := Guest.meter_bound (a+1) xs
    have := Guest.meter_bound 255 xs
    have dec : a ≠ 0 → Guest.meter (a-1) xs + 4 ≤ 45 * xs.length :=
      fun h => ih _ (by omega)
    repeat' first | split | omega

theorem meter_max (input : UInt8) (code : List UInt8) (small : code.length ≤ 256) :
    Guest.meter input.toNat code ≤ 11516 := by
  by_cases h : code.length = 256
  · have := meter_gap input.toNat code (by rw [h]; exact input.toNat_lt)
    omega
  · have := Guest.meter_bound input.toNat code
    omega

/-- Exact maximum marginal cost on lengths through 256. -/
def meterMax (n : Nat) : Nat := min (45 * n) 11516

theorem meter_le_max (input : UInt8) (code : List UInt8) (small : code.length ≤ 256) :
    Guest.meter input.toNat code ≤ meterMax code.length :=
  Nat.le_min.mpr ⟨Guest.meter_bound _ _, meter_max input code small⟩

def peakCode : List UInt8 := List.replicate 255 2 ++ [255]

def maxCode (n : Nat) : List UInt8 := if n = 256 then peakCode else List.replicate n 2

theorem peak_length : peakCode.length = 256 := by
  rw [peakCode, List.length_append, List.length_replicate]
  rfl

private theorem dec_prefix (n a : Nat) (rest : List UInt8) (room : n ≤ a) :
    Guest.meter a (List.replicate n 2 ++ rest) = 45 * n + Guest.meter (a-n) rest := by
  induction n generalizing a with
  | zero => simp
  | succ n ih =>
    rw [List.replicate_succ, List.cons_append, Guest.meter]
    have ha : a ≠ 0 := by omega
    simp only [show (2 : UInt8).toNat = 2 by rfl, ha, ite_false, ite_true, Nat.reduceEqDiff]
    rw [ih _ (by omega), show a - 1 - n = a - (n+1) by omega]
    omega

theorem peak_meter : Guest.meter (255 : UInt8).toNat peakCode = 11516 := by
  rw [peakCode, dec_prefix _ _ _ (by exact Nat.le_refl 255)]
  rfl

theorem maxCode_length (n : Nat) : (maxCode n).length = n := by
  unfold maxCode
  split
  · exact peak_length.trans (by omega)
  · exact List.length_replicate ..

theorem maxCode_meter (n : Nat) (small : n ≤ 256) :
    Guest.meter (255 : UInt8).toNat (maxCode n) = meterMax n := by
  unfold maxCode meterMax
  split
  · rw [peak_meter]; omega
  · have h := dec_prefix n 255 [] (by omega)
    rw [List.append_nil, Guest.meter, Nat.add_zero] at h
    exact h.trans (by omega)

end FormLang.Architecture.ServiceResident
