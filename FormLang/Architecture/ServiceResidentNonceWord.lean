import FormLang.Architecture.ServiceResidentPackedBytes
import FormLang.Sys.KResidentFraming

namespace FormLang.Architecture.ServiceResidentWitnessElf.Nonce
open Backend.X64 ServiceResidentPacked Sys.KResident

private theorem digits (w m n : Nat)
    (h : ∀ i (hi : i < (putLE w n).length),
      m / 256^i % 256 = (putLE w n)[i].toNat) : m % 256^w = n % 256^w := by
  induction w generalizing m n with
  | zero => simp [Nat.mod_one]
  | succ w ih =>
    simp only [putLE, List.length_cons] at h
    have lo := h 0 (Nat.zero_lt_succ _)
    simp at lo
    rw [Nat.pow_succ', Nat.mod_mul, Nat.mod_mul (x := n), lo]
    congr 2
    apply ih
    intro i hi
    rw [Nat.div_div_eq_div_mul, ← Nat.pow_succ']
    exact h (i+1) (Nat.succ_lt_succ hi)

/-- Eight aligned stores fix the low word even if memory has unbounded high bits. -/
theorem aligned_word (x : XSt) (p n : Nat) (aligned : p % 8 = 0) :
    (write x p (putLE 8 n)).m.mem p % 2^64 = n % 2^64 := by
  apply digits 8
  intro i hi
  have b := byte_write x p (putLE 8 n) i hi
  rw [putLE_length] at hi
  have off : (p+i) % 8 = i := by omega
  have base : cell (p+i) = p := by unfold cell; omega
  rw [Scrub.Low.byte, base, off] at b
  exact b

theorem word (x : XSt) (n : Nat) (fit : n < 2^64) :
    (write x 0x11b408 (putLE 8 n)).m.mem 0x11b408 % 2^64 = n := by
  rw [aligned_word _ _ _ (by decide), Nat.mod_eq_of_lt fit]

end FormLang.Architecture.ServiceResidentWitnessElf.Nonce
