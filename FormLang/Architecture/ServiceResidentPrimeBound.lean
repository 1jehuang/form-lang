import FormLang.Architecture.ServiceResidentPrimeRun

/-! Fuel counts projected startup steps up to the port-loop boundary, not cycles. -/
namespace FormLang.Architecture.ServiceResidentWitnessElf.Prime

variable {s t : S} {n : Nat}

theorem past (runEq : run n s = some t) (endPc : t.pc = 0x11e1e2)
    (k : Nat) (gt : n < k) : run k s = none := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_lt gt
  rw [Nat.add_assoc, run_add, runEq]
  change run (m+1) t = none
  rw [run, step, ite_eq_left endPc]
  rfl

theorem exact (runEq : run n s = some t) (endPc : t.pc = 0x11e1e2) (k : Nat) :
    (∃ u, run k s = some u ∧ u.pc = 0x11e1e2) ↔ k = n := by
  constructor
  · rintro ⟨u, q, pc⟩
    rcases Nat.lt_trichotomy k n with lt | eq | gt
    · rw [past q pc n lt] at runEq
      contradiction
    · exact eq
    · rw [past runEq endPc k gt] at q
      contradiction
  · rintro rfl
    exact ⟨t, runEq, endPc⟩

theorem Path.prefix_run (p : Path s t n) (h : Text (image s.mem)) (k : Nat) (le : k ≤ n) :
    ∃ u, run k s = some u ∧ Keeps s.mem u.mem ∧ Text (image u.mem) ∧ run (n-k) u = some t := by
  induction k generalizing s n with
  | zero => exact ⟨s, rfl, Keeps.refl _, h, p.run_eq h⟩
  | succ k ih =>
    cases p with
    | refl => exact False.elim (Nat.not_succ_le_zero _ le)
    | @fire _ _ op j m a b c tail =>
      have frame := c.keeps j
      obtain ⟨u, q, keep, text, rest⟩ := ih tail (frame.text h) (Nat.le_of_succ_le_succ le)
      rw [Nat.succ_sub_succ_eq_sub, run, step, ite_eq_right a, b h]
      exact ⟨u, q, frame.trans keep, text, rest⟩

#print axioms past
#print axioms exact
#print axioms Path.prefix_run
end FormLang.Architecture.ServiceResidentWitnessElf.Prime
