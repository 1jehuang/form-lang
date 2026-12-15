import FormLang.Architecture.ServicePlatformSettleStart

namespace FormLang.Architecture.ServicePlatformSettleRetire
open Sys.KBootQuota Sys.KAdmission

/-- The ledger at reset return already has the contents required by `retire`. -/
theorem calls (r : Mem) {m i} (live : Held m i 1 false)
    (clear : ∀ k, k < 1024 → m (data i + k) = 0) :
    ∃ n, Call r i .finish (select m i) n 1 ∧ Held n i 1 true ∧
      Call r i .reserve n n 0 ∧ Same (!i) m n ∧ (∀ j, j < base → n j = m j) := by
  obtain ⟨n, ⟨w, ⟨_, _, _, wiped⟩, finish, _, stale⟩, done, peer, _⟩ := retire r live
  have eq : w = m := by
    funext j
    rw [wiped]
    split
    · rename_i h
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h.1
      exact (clear k (by omega)).symm
    · rfl
  rw [eq] at finish
  refine ⟨n, finish, done, stale, peer, ?_⟩
  obtain ⟨_, _, _, _, _, below⟩ := finish
  intro j hj
  rw [below j hj]
  exact ite_eq_right (show j ≠ base + Sys.Kernel.CUR by omega)

#print axioms calls
end FormLang.Architecture.ServicePlatformSettleRetire
