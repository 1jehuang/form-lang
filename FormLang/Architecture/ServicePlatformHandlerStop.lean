import FormLang.Architecture.ServicePlatformHandler

/-! The current handler runner ends at this PC. This is not a physical halt. -/
namespace FormLang.Architecture.ServicePlatformHandlerStop
open ServicePlatformHandlerStep (run step)

theorem stop (lsr : Nat → Nat) (m : BootByteWalk.Bytes) (s : BootSerialReturn.S)
    (eq : s.pc = 0x100521) : step lsr m s = none := by
  simp only [step, ServicePlatformHandlerStep.decode, eq]
  rfl

private theorem maximal {lsr m n s t j w} (p : run lsr m n s = some t)
    (pc : t.pc = 0x100521) (q : run lsr m j s = some w) : j ≤ n := by
  apply Nat.le_of_not_gt
  intro lt
  obtain ⟨v, pre, post⟩ := ServicePlatformHandlerRun.split q n (Nat.le_of_lt lt)
  have same : t = v := Option.some.inj (p.symm.trans pre)
  subst v
  cases e : j - n with
  | zero => omega
  | succ k =>
    rw [e, ServicePlatformHandlerRun.run, stop lsr m t pc] at post
    contradiction

theorem exact {lsr m n s t} (p : run lsr m n s = some t) (pc : t.pc = 0x100521)
    (j : Nat) : (∃ w, run lsr m j s = some w ∧ w.pc = 0x100521) ↔ j = n := by
  constructor
  · rintro ⟨w, q, hw⟩
    exact Nat.le_antisymm (maximal p pc q) (maximal q hw p)
  · rintro rfl
    exact ⟨t, p, pc⟩

#print axioms stop
#print axioms exact
end FormLang.Architecture.ServicePlatformHandlerStop
