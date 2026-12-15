import FormLang.Architecture.ServiceResidentScrubReplay

namespace FormLang.Architecture.ServiceResidentWipe.Scrub

theorem blocked {code rd n s t} (p : run code rd n s = some t) (silent : t.out = none)
    (stop : step code rd t = none) :
    (∀ k u, run code rd k s = some u → k ≤ n ∧ u.out = none) ∧
    (∀ k, n < k → run code rd k s = none) := by
  have beyond : ∀ k, n < k → run code rd k s = none := by
    intro k gt
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_lt gt
    rw [Nat.add_assoc, run_add, p]
    change run code rd (m+1) t = none
    rw [run, stop]
    rfl
  refine ⟨?_, beyond⟩
  intro k u q
  rcases Nat.lt_trichotomy k n with lt | eq | gt
  · refine ⟨Nat.le_of_lt lt, ?_⟩
    -- As in first, an earlier output would halt execution before n.
    cases h : u.out with
    | none => rfl
    | some v =>
      have sent : u.out ≠ none := by simp [h]
      rw [past q sent n lt] at p
      contradiction
  · subst k
    rw [Option.some.inj (q.symm.trans p)]
    exact ⟨Nat.le_refl _, silent⟩
  · rw [beyond k gt] at q
    contradiction

theorem Path.missing {rd s t n op len} (p : Path rd s t n)
    (f : ∀ {m}, Text m → fetch m t.pc = some (op,len))
    (fail : act rd op len t = none) (silent : t.out = none)
    {code} (ok : Intact code t.stores) :
    (∀ k u, run code rd k s = some u → k ≤ n ∧ u.out = none) ∧
    (∀ k, n < k → run code rd k s = none) := by
  apply blocked (p.execute ok) silent
  rw [Scrub.step, f (ok _ ⟨[], rfl⟩)]
  exact fail

#print axioms blocked
#print axioms Path.missing
end FormLang.Architecture.ServiceResidentWipe.Scrub
