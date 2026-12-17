import FormLang.Architecture.ServiceResidentTransferDefs

namespace FormLang.Architecture.ServiceResidentWitnessElf.Transfer
open Backend.X64 Sys.KService
open ServiceResidentStage (Op Addr Trace Paid Handoff Ready Copied sites cost copyCost)
open Gate (S)
open Packet (data Code)

theorem Path.trace {i q p x t y n} (h : Path i q p x t y n) : ServiceResidentStage.Trace p x t y n := by
  induction h with
  | done => exact .done
  | step f j _ _ ih => exact .step f j ih

theorem Path.join {i q p x r y t z n m} (a : Path i q p x r y n)
    (b : Path i q r y t z m) : Path i q p x t z (n+m) := by
  induction a with
  | done => rwa [Nat.zero_add]
  | step f j perm _ ih =>
    rw [Nat.add_right_comm]
    exact .step f j perm (ih b)

theorem unique {p x r y t z n} (a : ServiceResidentStage.Trace p x r y n) (b : ServiceResidentStage.Trace p x t z n) :
    r = t ∧ y = z := by
  induction a with
  | done => cases b; exact ⟨rfl, rfl⟩
  | step f j _ ih =>
    cases b with
    | step f' j' tail =>
      rw [f] at f'
      cases f'
      rw [j] at j'
      cases j'
      exact ih tail

theorem Path.cut {i q p x t y n} (h : Path i q p x t y n) (k : Nat) (le : k ≤ n) :
    ∃ r z, Path i q p x r z k ∧ Path i q r z t y (n-k) := by
  induction k generalizing p x n with
  | zero => exact ⟨p, x, .done, h⟩
  | succ k ih =>
    cases h with
    | done => exact False.elim (Nat.not_succ_le_zero k le)
    | step f j perm tail =>
      obtain ⟨r, z, pre, post⟩ := ih tail (Nat.le_of_succ_le_succ le)
      rw [Nat.succ_sub_succ_eq_sub]
      exact ⟨r, z, .step f j perm pre, post⟩

#print axioms Path.trace
#print axioms Path.join
#print axioms unique
#print axioms Path.cut

end FormLang.Architecture.ServiceResidentWitnessElf.Transfer
