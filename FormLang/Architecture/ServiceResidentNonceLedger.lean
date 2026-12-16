import FormLang.Architecture.ServiceResidentNonceExecute
import FormLang.Architecture.ServiceResidentRawIndex

namespace FormLang.Architecture.ServiceResidentWitnessElf.Nonce
open Sys.KResident ServiceResident.Raw

theorem agrees {x u st d i j ok c n v} (r : Result x u st d i j ok c n v)
    (fit : n < 2^64) (full : ok = true) {h : Header} (valid : h.Valid)
    (first : window d 0 8 = h.bytes.take 8) : h.nonce = n := by
  have size : c = 8 := by simpa [full] using r.size
  have taken := r.taken
  rw [size, first, Header.bytes, List.append_assoc, List.take_left' (putLE_length 8 h.nonce),
    List.take_of_length_le (Nat.le_of_eq (putLE_length 8 n))] at taken
  have read := getLE_putLE 8 n [] fit
  rw [taken, getLE_putLE 8 _ _ valid.nonceFits] at read
  exact (Prod.mk.inj (Option.some.inj read)).1

theorem tape {h : Header} (d : Nat → UInt8) (valid : h.Valid)
    (eq : window d 0 h.bytes.length = h.bytes) : window d 0 8 = h.bytes.take 8 := by
  -- The fixed-width prefix exists even without header validity.
  clear valid
  have len : 8 ≤ h.bytes.length := by
    simp only [Header.bytes, List.length_append, putLE_length]
    omega
  simpa only [window, ← List.map_take, List.take_range, Nat.min_eq_left len] using
    congrArg (List.take 8) eq

#print axioms agrees
#print axioms tape
end FormLang.Architecture.ServiceResidentWitnessElf.Nonce
