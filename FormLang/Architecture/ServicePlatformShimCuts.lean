import FormLang.Architecture.ServicePlatformShimStep

namespace FormLang.Architecture.ServicePlatformShimCuts
open ServicePlatformShimStep

variable {p x m q y b n} (h : Path p x m q y b n)
include h

/-- Cut anywhere, including before the first step or after the last. -/
theorem split (j : Nat) (le : j ≤ n) :
    ∃ r z c, Path p x m r z c j ∧ Path r z c q y b (n-j) := by
  induction h generalizing j with
  | done =>
    obtain rfl := Nat.eq_zero_of_le_zero le
    exact ⟨_, _, _, .done, .done⟩
  | cons eq tail ih =>
    cases j with
    | zero => exact ⟨_, _, _, .done, .cons eq tail⟩
    | succ j =>
      obtain ⟨r, z, c, pre, post⟩ := ih j (Nat.le_of_succ_le_succ le)
      rw [Nat.succ_sub_succ_eq_sub]
      exact ⟨r, z, c, .cons eq pre, post⟩

theorem unique {q' y' b'} (s : Path p x m q' y' b' n) :
    q = q' ∧ y = y' ∧ b = b' := by
  simpa only [Option.some.injEq, Prod.mk.injEq] using h.exec.symm.trans s.exec

theorem next {r z c j} (pre : Path p x m r z c j) (lt : j < n) :
    ∃ u v d, step r z c = some (u,v,d) ∧ Path u v d q y b (n-(j+1)) := by
  obtain ⟨_, _, _, prefixPath, rest⟩ := split h j (Nat.le_of_lt lt)
  obtain ⟨rfl, rfl, rfl⟩ := unique pre prefixPath
  have len : n - j = (n - (j+1)) + 1 := by omega
  rw [len] at rest
  cases rest with
  | cons eq tail => exact ⟨_, _, _, eq, tail⟩

#print axioms split
#print axioms unique
#print axioms next
end FormLang.Architecture.ServicePlatformShimCuts
