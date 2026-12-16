import FormLang.Architecture.ServiceResidentEnrollExecute
import FormLang.Architecture.ServiceResidentEnrollBound
import FormLang.Architecture.ServiceResidentNonce

namespace FormLang.Architecture.ServiceResidentWitnessElf.Enroll
open Backend.X64 Sys.KResident
open ServicePilotWirePoll (Status)

/-- Successful hello and nonzero nonce in the fixed 64-bit resident projection. -/
theorem nonce_cost {i k n} (st : Status) (le : i ≤ k) (nz : n ≠ 0) :
    Nonce.price st i k true 8 n = 1512 + 8*k := by
  simp only [Nonce.price, Hello.price, Hello.bill, Traffic.send, List.length_map,
    Hello.length, Nonce.cost, Nonce.bill, nz, ite_true, ite_false, true_and, Ne, not_false_eq_true]
  omega

/-- Total projected instruction bill through installation or refusal and scrub. -/
theorem Result.charged {ram x p st d u h j ok ys k v}
    (r : Result ram x p st d u h j ok ys k v) (bound : u.reads ≤ 15000000)
    (g : good h) (walk : Traffic.Walk st u.reads (payload h) j ok ys) :
    (ok = true → h.enabled ≠ 0 →
      1512 + 8*u.reads + k = 1720 + 8*j + 106*h.accounts.length ∧
      1512 + 8*u.reads + k ≤ 2288003416) ∧
    (ok = false ∨ h.enabled = 0 → 1512 + 8*u.reads + k + 20523 ≤ 2288023933) := by
  obtain ⟨lo, hi⟩ := bounds g walk
  obtain ⟨len, cap, _⟩ := payload_size g
  have rows : h.accounts.length ≤ 16 := by
    rcases g with valid | ⟨_, _, _, empty⟩
    · rw [ite_eq_right valid.enabled] at len
      omega
    · simp [empty]
  constructor
  · intro pass nz
    have cost := (r.success pass nz).2.2.1
    omega
  · intro bad
    have cost := (r.reject bad).1
    omega

#print axioms nonce_cost
#print axioms Result.charged

end FormLang.Architecture.ServiceResidentWitnessElf.Enroll
