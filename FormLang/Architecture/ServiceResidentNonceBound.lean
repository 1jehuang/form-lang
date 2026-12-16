import FormLang.Architecture.ServiceResidentNonceExecute
import FormLang.Architecture.ServiceResidentAbortWalk

namespace FormLang.Architecture.ServiceResidentWitnessElf.Nonce
open Sys.KResident

theorem bound {st i j ok n ys} (p : Traffic.Walk st i (Traffic.receive (putLE 8 n)) j ok ys) :
    i ≤ j ∧ j ≤ i + 8000000 ∧
    (ok = true → n ≠ 0 → 115 ≤ cost st i j ok ys.length n ∧ cost st i j ok ys.length n ≤ 64000051) ∧
    (ok = true → n = 0 → 117 ≤ cost st i j ok ys.length n ∧ cost st i j ok ys.length n ≤ 64000053) ∧
    (ok = false → 10 ≤ cost st i j ok ys.length n ∧ cost st i j ok ys.length n ≤ 64000047) := by
  obtain ⟨_, pass, _, walk, lo, hi, full⟩ :=
    ServiceResident.Abort.finite st i _ (Traffic.receive_fixed (putLE 8 n))
  obtain ⟨rfl, rfl, rfl⟩ := walk.unique p
  have len : (Traffic.receive (putLE 8 n)).length = 8 := by
    rw [Traffic.receive, List.length_map, putLE_length]
  cases pass with
  | false =>
    obtain ⟨_, _, _, cut, _⟩ := p.failed
    rw [cut, List.length_append, List.length_cons] at len
    simp only [cost, bill, Bool.false_eq_true, ↓reduceIte, false_implies, true_implies,
      true_and, extra] at lo hi ⊢
    split <;> omega
  | true =>
    have eq := congrArg List.length (full rfl)
    simp only [cost, bill, ↓reduceIte, Bool.true_eq_false, false_implies, true_implies,
      and_true] at lo hi ⊢
    split <;> omega

#print axioms bound

end FormLang.Architecture.ServiceResidentWitnessElf.Nonce
