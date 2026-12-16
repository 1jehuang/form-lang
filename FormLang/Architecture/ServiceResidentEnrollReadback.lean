import FormLang.Architecture.ServiceResidentNonceWord
import FormLang.Architecture.ServiceResidentNonceDefs
import FormLang.Architecture.ServiceResidentTrafficPoll

namespace FormLang.Architecture.ServiceResidentWitnessElf.Enroll
open Backend.X64 Sys.KResident
open ServicePilotWirePoll (Status)
open ServiceResidentPacked

def maskAt (m : Prime.Mem) (p : Nat) : Nat :=
  (Prime.image m p).toNat + 256 * (Prime.image m (p+1)).toNat

private theorem image_byte (x : XSt) (p : Nat) :
    (Prime.image x.m.mem p).toNat = Scrub.Low.byte x p := by
  simp [Prime.image, Scrub.Low.byte, cell]
  rfl

theorem mask_word (x : XSt) (p n : Nat) (fit : n < 2^16) :
    maskAt (write x p (putLE 2 n)).m.mem p = n := by
  erw [maskAt, image_byte, image_byte, byte_write x p (putLE 2 n) 0 (by simp [putLE_length]),
    byte_write x p (putLE 2 n) 1 (by simp [putLE_length])]
  simp [putLE]
  omega

private theorem digit (w n i : Nat) (hi : i < (putLE w n).length) :
    (putLE w n)[i].toNat = n / 256^i % 256 := by
  induction w generalizing n i with
  | zero => simp [putLE] at hi
  | succ w ih =>
    cases i with
    | zero => simp [putLE]
    | succ i =>
      rw [Nat.pow_succ', ← Nat.div_div_eq_div_mul]
      exact ih (n / 256) i (Nat.lt_of_succ_lt_succ hi)

theorem echo_word {m : Prime.Mem} {n : Nat} (read : m 0x11b408 = n) :
    ServiceLoader.block (Prime.image m) 0x11b408 8 = putLE 8 n := by
  apply List.ext_getElem
  · simp [ServiceLoader.block, putLE_length]
  intro i hi hj
  simp only [ServiceLoader.block, List.length_ofFn] at hi
  have off : (0x11b408+i) % 8 = i := by omega
  have base : 0x11b408+i - (0x11b408+i) % 8 = 0x11b408 := by omega
  apply UInt8.toNat_inj.mp
  rw [digit]
  simp only [ServiceLoader.block, List.getElem_ofFn, Prime.image]
  rw [base, off, read]
  simp

#print axioms mask_word
#print axioms echo_word

end FormLang.Architecture.ServiceResidentWitnessElf.Enroll
