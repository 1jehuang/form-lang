import FormLang.Architecture.ServicePilotTickSuffix

namespace FormLang.Architecture.ServicePilotTickCuts

theorem split {p x q z n} (h : ServicePilotLiveDecode.Trace p x q z n) (j : Nat) (le : j ≤ n) :
    ∃ pc y, ServicePilotLiveDecode.Trace p x pc y j ∧ ServicePilotLiveDecode.Trace pc y q z (n-j) := by
  induction h generalizing j with
  | done =>
    cases Nat.eq_zero_of_le_zero le
    exact ⟨_, _, .done, .done⟩
  | step lo pos hi d f tail ih =>
    cases j with
    | zero => exact ⟨_, _, .done, .step lo pos hi d f tail⟩
    | succ j =>
      obtain ⟨pc, y, pre, rest⟩ := ih j (Nat.le_of_succ_le_succ le)
      rw [Nat.succ_sub_succ_eq_sub]
      exact ⟨pc, y, .step lo pos hi d f pre, rest⟩

theorem unique {p x pc y pc' y' j} (h : ServicePilotLiveDecode.Trace p x pc y j) (r : ServicePilotLiveDecode.Trace p x pc' y' j) :
    pc = pc' ∧ y = y' := by
  obtain ⟨l, eq, rest⟩ := ServicePilotTickSuffix.take h r (Nat.le_refl j)
  have zero : l = 0 := Nat.add_left_cancel (eq.trans (Nat.add_zero j).symm)
  subst l
  cases rest
  exact ⟨rfl, rfl⟩

end FormLang.Architecture.ServicePilotTickCuts
