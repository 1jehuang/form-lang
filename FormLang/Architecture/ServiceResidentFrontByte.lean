import FormLang.Architecture.ServiceResidentPackedBytes
import FormLang.Architecture.ServiceResidentRawIndex
import FormLang.Architecture.ServiceResidentPrimeDefs

/-! Input prefixes in the sequential controller's packed memory projection. -/
namespace FormLang.Architecture.ServiceResidentWitnessElf.Nonce
open Backend.X64 ServiceResidentPacked ServiceResident.Raw

theorem put_input (x : XSt) (d : Nat → UInt8) (k : Nat) :
    store (write x 0x11b408 (window d 0 k)) (0x11b408+k) (d k) =
      write x 0x11b408 (window d 0 (k+1)) := by
  have step : window d 0 (k+1) = window d 0 k ++ [d k] := by
    simp [window, List.range_succ]
  rw [step, write_append, window_length]
  rfl

theorem bytes_input (x : XSt) (d : Nat → UInt8) (k a : Nat) :
    Prime.image (write x 0x11b408 (window d 0 k)).m.mem a =
      if 0x11b408 ≤ a ∧ a < 0x11b408+k then d (a-0x11b408) else Prime.image x.m.mem a := by
  change (Scrub.Low.byte (write x 0x11b408 (window d 0 k)) a).toUInt8 = _
  split
  · next h =>
      have b := byte_write x 0x11b408 (window d 0 k) (a-0x11b408) (by rw [window_length]; omega)
      rw [Nat.add_sub_of_le h.1] at b
      rw [b]
      simp [window]
  · rw [byte_write_frame _ _ _ _ (by rw [window_length]; omega)]
    rfl

end FormLang.Architecture.ServiceResidentWitnessElf.Nonce
