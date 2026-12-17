import FormLang.Architecture.ServiceResidentTransmitPorts

namespace FormLang.Architecture.ServiceResidentWitnessElf.Transmit
open Backend.X64
open Dispatch.Low (touch)
open Packet (Code)
open Scrub.Low (byte)
open Sys.KResident (Entry)
open ServicePilotWirePoll (Status)

private theorem extractLE (width n k : Nat) (lt : k < width) :
    ((Sys.KResident.putLE width n)[k]?).getD 0 = (n / 256^k % 256).toUInt8 := by
  induction width generalizing n k with
  | zero => omega
  | succ width ih =>
    cases k with
    | zero => apply UInt8.toNat_inj.mp; simp [Sys.KResident.putLE]
    | succ k =>
      rw [Nat.pow_succ', ← Nat.div_div_eq_div_mul]
      exact ih (n / 256) k (Nat.lt_of_succ_lt_succ lt)

theorem digit (m : Prime.Mem) {a k : Nat} (lo : a%8 = 0) (lt : k < 8) :
    Prime.image m (a+k) = ((Sys.KResident.putLE 8 (m a))[k]?).getD 0 := by
  have off : (a+k)%8 = k := by omega
  rw [extractLE 8 _ k lt, Prime.image, off, Nat.add_sub_cancel]

theorem low (n : Nat) : (n%2^32).toUInt8 = n.toUInt8 := by
  apply UInt8.toNat_inj.mp
  change n % 2^32 % 256 = n % 256
  exact Nat.mod_mod_of_dvd n (by decide)

#print axioms digit
#print axioms low

end FormLang.Architecture.ServiceResidentWitnessElf.Transmit
