import FormLang.Architecture.ServicePlatformInstallStep

/-! Prefix cuts and unique fuel to the boundary after LIDT. -/
namespace FormLang.Architecture.ServicePlatformInstallCuts
open ServicePlatformInstallStep

theorem split {s t : State} {n j} (p : Path s t n) (h : j ≤ n) :
    ∃ u, Path s u j ∧ Path u t (n-j) := by
  induction j generalizing s n with
  | zero => exact ⟨s, .refl _, p⟩
  | succ j ih =>
    cases p with
    | refl => omega
    | step f tail =>
      obtain ⟨u, a, b⟩ := ih tail (Nat.le_of_succ_le_succ h)
      rw [Nat.succ_sub_succ_eq_sub]
      exact ⟨u, .step f a, b⟩

private theorem noExtension {s t u : State} {n j} (p : Path s t n)
    (q : Path s u j) (stop : u.pc = 0x1000c9) : n ≤ j := by
  apply Nat.le_of_not_gt
  intro h
  obtain ⟨v, a, b⟩ := split p (Nat.le_of_lt h)
  have eq : v = u := Option.some.inj ((replay.mpr a).symm.trans (replay.mpr q))
  subst v
  generalize e : n - j = d at b
  cases b with
  | refl => omega
  | step f _ => rw [stop] at f; contradiction

theorem exact {s t : State} {n} (p : Path s t n) (endpc : t.pc = 0x1000c9) (k : Nat) :
    (∃ u, run k s = some u ∧ u.pc = 0x1000c9) ↔ k = n := by
  constructor
  · rintro ⟨u, ok, pc⟩
    have q := replay.mp ok
    exact Nat.le_antisymm (noExtension q p endpc) (noExtension p q pc)
  · rintro rfl
    exact ⟨t, replay.mpr p, endpc⟩

#print axioms split
#print axioms exact
end FormLang.Architecture.ServicePlatformInstallCuts
