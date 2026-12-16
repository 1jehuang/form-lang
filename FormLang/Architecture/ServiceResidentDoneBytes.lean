import FormLang.Architecture.ServiceResidentDoneDefs

namespace FormLang.Architecture.ServiceResidentWitnessElf.Done
open Backend.X64 Sys.KResident
open ServicePilotWirePoll (Status)
open Enroll (S Core machine point)

theorem Field.length (w : Field) (n : Nat) : (w.bytes n).length = w.size := by
  cases w with
  | banner => rw [Field.bytes, Field.size]; decide +kernel
  | count => exact putLE_length 8 n

private theorem digit (width n k : Nat) (lt : k < width) :
    ((putLE width n)[k]?).getD 0 = (n / 256^k % 256).toUInt8 := by
  induction width generalizing n k with
  | zero => omega
  | succ width ih =>
    cases k with
    | zero => apply UInt8.toNat_inj.mp; simp [putLE]
    | succ k =>
      rw [Nat.pow_succ', ← Nat.div_div_eq_div_mul]
      exact ih (n / 256) k (Nat.lt_of_succ_lt_succ lt)

theorem Content.byte {m n} (a : Content m n) (w : Field) {k : Nat} (lt : k < w.size) :
    Prime.image m (w.base+k) = ((w.bytes n)[k]?).getD 0 := by
  cases w with
  | banner =>
    change k < 4 at lt
    rw [Field.bytes, ← a.magic, List.getElem?_eq_getElem (by simpa [ServiceLoader.block] using lt)]
    simp only [ServiceLoader.block, Field.base, List.getElem_ofFn, Option.getD_some]
  | count =>
    change k < 8 at lt
    have off : (0x11b400+k) % 8 = k := by omega
    rw [Field.bytes, digit 8 n k lt, Field.base, Prime.image, off, Nat.add_sub_cancel, a.number]

#print axioms Field.length
#print axioms Content.byte

end FormLang.Architecture.ServiceResidentWitnessElf.Done
