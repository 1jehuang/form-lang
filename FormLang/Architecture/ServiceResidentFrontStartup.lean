import FormLang.Architecture.ServiceResidentPrime

namespace FormLang.Architecture.ServiceResidentWitnessElf.Nonce

/-- Every successful setup prefix preserves the frame. Only the final cut reaches handoff. -/
theorem setup_at {ram cpu plan x n p} (boot : Startup.Run ram cpu plan x)
    (ran : Prime.run n (Prime.start x) = some p) :
    n ≤ 1419 ∧ Prime.Keeps x.m.mem p.mem ∧ (p.pc = 0x11e1e2 → Prime.Setup x p) := by
  have set := Prime.setup boot
  have le : n ≤ 1419 := by
    apply Nat.le_of_not_gt
    intro gt
    rw [Prime.past set.actual set.boundary.1 n gt] at ran
    contradiction
  obtain ⟨v, cut⟩ := set.cuts n le
  have eq := Option.some.inj (cut.taken.symm.trans ran)
  refine ⟨le, eq ▸ cut.frame, ?_⟩
  intro pc
  have cost := (set.cost n).mp ⟨p, ran, pc⟩
  rw [cost] at ran
  rw [Option.some.inj (ran.symm.trans set.actual)]
  exact set

/-- An aligned setup store cannot touch a byte outside the terminal write set. -/
theorem intact {m n : Prime.Mem} (h : Prime.Keeps m n) (a : Nat)
    (away : ¬ServiceResidentWipe.Written a) : Prime.image n a = Prime.image m a := by
  have outside : ¬Prime.Allowed (a - a % 8) := by
    unfold ServiceResidentWipe.Written ServiceResidentWipe.Scanned at away
    unfold Prime.Allowed Scheduler.GP
    omega
  unfold Prime.image
  rw [h _ outside]

#print axioms setup_at
#print axioms intact

end FormLang.Architecture.ServiceResidentWitnessElf.Nonce
