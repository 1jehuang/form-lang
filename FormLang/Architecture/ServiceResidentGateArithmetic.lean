import FormLang.Architecture.ServiceResidentGateDefs

namespace FormLang.Architecture.ServiceResidentWitnessElf.Gate
open Backend.X64
open Dispatch.Low (Hit Stable touch)
open Sys.KReady.X64 (addr view)
open Sys.Kernel (CUR)

def offset (r : Nat) := (r + 2^64 - 64) % 2^64

private theorem offset_eq {r : Nat} (a : 64 ≤ r) (h : r < 2^64) : offset r = r - 64 := by
  unfold offset
  rw [show r + 2^64 - 64 = r - 64 + 2^64 by omega, Nat.add_mod_right,
    Nat.mod_eq_of_lt (by omega)]

theorem accepted {r : Nat} (h : r < 2^64) : offset r ≤ 63 ↔ 64 ≤ r ∧ r < 128 := by
  by_cases a : 64 ≤ r
  · rw [offset_eq a h]
    omega
  · unfold offset
    rw [Nat.mod_eq_of_lt (by omega)]
    omega

theorem indexed {r : Nat} (a : 64 ≤ r) (b : r < 128) :
    offset r / 4 = (r - 64) / 4 ∧ offset r / 4 < 16 ∧ (r+64) % 2^64 = r+64 := by
  rw [offset_eq a (by omega), Nat.mod_eq_of_lt (show r + 64 < 2^64 by omega)]
  omega

theorem selected (m i : Nat) (b : i < 16) : (m % 2^16).testBit (i % 32) = m.testBit i := by
  rw [Nat.mod_eq_of_lt (show i < 32 by omega)]
  rw [Nat.testBit_mod_two_pow]
  simp [b]

theorem aligned (r : Nat) : r % 2^32 % 4 = r % 4 :=
  Nat.mod_mod_of_dvd r (by decide)

#print axioms accepted
#print axioms indexed
#print axioms selected
#print axioms aligned

end FormLang.Architecture.ServiceResidentWitnessElf.Gate
