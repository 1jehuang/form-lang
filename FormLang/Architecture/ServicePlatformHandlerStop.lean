import FormLang.Architecture.ServicePlatformHandler

/-! The current handler runner ends at this PC. This is not a physical halt. -/
namespace FormLang.Architecture.ServicePlatformHandlerStop
open ServicePlatformHandlerStep (run step)

theorem stop (lsr : Nat → Nat) (m : BootByteWalk.Bytes) (s : BootSerialReturn.S)
    (eq : s.pc = 0x100521) : step lsr m s = none := by
  simp only [step, ServicePlatformHandlerStep.decode, eq]
  rfl

section
variable (step : BootSerialReturn.S → Option BootSerialReturn.S) (pc : Nat)
    (stop : ∀ s, s.pc = pc → step s = none)
include stop

private theorem maximal {n s t j w} (p : ServicePlatformHandlerRun.run step n s = some t)
    (done : t.pc = pc) (q : ServicePlatformHandlerRun.run step j s = some w) : j ≤ n := by
  apply Nat.le_of_not_gt
  intro lt
  obtain ⟨v, pre, post⟩ := ServicePlatformHandlerRun.split q n (Nat.le_of_lt lt)
  have same : t = v := Option.some.inj (p.symm.trans pre)
  subst v
  cases e : j - n with
  | zero => omega
  | succ k =>
    rw [e, ServicePlatformHandlerRun.run, stop t done] at post
    contradiction

theorem exactAt {n s t} (p : ServicePlatformHandlerRun.run step n s = some t)
    (done : t.pc = pc) (j : Nat) :
    (∃ w, ServicePlatformHandlerRun.run step j s = some w ∧ w.pc = pc) ↔ j = n := by
  constructor
  · rintro ⟨w, q, hw⟩
    exact Nat.le_antisymm (maximal step pc stop p done q) (maximal step pc stop q hw p)
  · rintro rfl
    exact ⟨t, p, done⟩
end

theorem exact {lsr m n s t} (p : run lsr m n s = some t) (pc : t.pc = 0x100521)
    (j : Nat) : (∃ w, run lsr m j s = some w ∧ w.pc = 0x100521) ↔ j = n :=
  exactAt (step lsr m) 0x100521 (stop lsr m) p pc j

#print axioms stop
#print axioms exactAt
#print axioms exact
end FormLang.Architecture.ServicePlatformHandlerStop
