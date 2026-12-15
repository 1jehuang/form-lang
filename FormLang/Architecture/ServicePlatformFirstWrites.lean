import FormLang.Architecture.ServicePlatformAccess
import FormLang.Architecture.BootTSS

namespace FormLang.Architecture.ServicePlatformFirstWrites
open BootByteWalk

/-- Store eight little-endian bytes without requiring alignment. -/
def put (m : Bytes) (a v : Nat) : Bytes := fun j =>
  if a ≤ j ∧ j < a + 8 then UInt8.ofNat (v / 256^(j-a)) else m j

theorem readback (m : Bytes) (a v : Nat) : word (put m a v) a = v % 2^64 := by
  have inside (j : Nat) (lt : j < 8) : put m a v (a+j) =
      UInt8.ofNat (v / 256^j) := by
    rw [put,ite_eq_left (by omega),Nat.add_sub_cancel_left]
  have chunk (k j : Nat) (le : j+k ≤ 8) :
      readLE (put m a v) (a+j) k = v / 256^j % 256^k := by
    induction k generalizing j with
    | zero => simp [readLE,Nat.mod_one]
    | succ k ih =>
      rw [readLE,inside j (by omega),Nat.add_assoc,ih (j+1) (by omega),
        Nat.pow_succ 256 j,← Nat.div_div_eq_div_mul,UInt8.toNat_ofNat',show 256^(k+1) = 256 * 256^k from Nat.pow_succ']
      exact Nat.mod_mul.symm
  exact (chunk 8 0 (by decide)).trans (by simp)

theorem off (m : Bytes) (a v j : Nat) (sep : j < a ∨ a+8 ≤ j) : put m a v j = m j :=
  ite_eq_right (by omega)

theorem valid {m : Bytes} (ok : ServicePlatformAccess.Valid m) (a v : Nat)
    (lo : a+8 ≤ 0x103000) : ServicePlatformAccess.Valid (put m a v) := by
  have above (p n : Nat) (hp : 0x103000 ≤ p) : readLE (put m a v) p n = readLE m p n := by
    induction n generalizing p with
    | zero => rfl
    | succ n ih => rw [readLE, readLE.eq_2 m p n, off m a v p (by omega), ih _ (by omega)]
  intro t l hl
  have base : 0x103000 ≤ Sys.KBootPages.root t * 4096 := by cases t <;> decide
  rw [word, above _ 8 (Nat.le_trans base (Nat.le_add_right _ _))]
  exact ok t l hl

theorem stack (m : Bytes) (b : ByteArray) :
    put m 0x1010c4 0x10d000 = BootTSS.writeStack m 0x1010c0 (BootTSS.planned b false) := rfl

end FormLang.Architecture.ServicePlatformFirstWrites
