import FormLang.Architecture.ServiceResidentScrubRun

/-! Exact instruction counts for the resident projection, not hardware cycles. -/
namespace FormLang.Architecture.ServiceResidentWipe.Scrub

variable {code : Source} {rd : Reader} {n : Nat} {s t : S}

theorem past (p : run code rd n s = some t) (out : t.out ≠ none)
    (k : Nat) (gt : n < k) : run code rd k s = none := by
  have stop : step code rd t = none := by
    unfold step
    cases fetch (code t.stores) t.pc with
    | none => rfl
    | some pair => exact halted out rd pair.1 pair.2
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_lt gt
  rw [Nat.add_assoc, run_add, p]
  change run code rd (m+1) t = none
  rw [run, stop]
  rfl

theorem first (p : run code rd n s = some t) (out : t.out ≠ none) (k : Nat) :
    (∃ u, run code rd k s = some u ∧ u.out ≠ none) ↔ k = n := by
  constructor
  · rintro ⟨u, q, sent⟩
    rcases Nat.lt_trichotomy k n with lt | eq | gt
    · rw [past q sent n lt] at p
      contradiction
    · exact eq
    · rw [past p out k gt] at q
      contradiction
  · rintro rfl
    exact ⟨t, p, out⟩

theorem cut (p : run code rd n s = some t) (out : t.out ≠ none)
    (k : Nat) (lt : k < n) :
    ∃ u, run code rd k s = some u ∧ u.out = none ∧ run code rd (n-k) u = some t := by
  have split := run_add code rd k (n-k) s
  rw [Nat.add_sub_of_le (Nat.le_of_lt lt), p] at split
  cases q : run code rd k s with
  | none => rw [q] at split; cases split
  | some u =>
    rw [q] at split
    refine ⟨u, rfl, ?_, split.symm⟩
    exact Decidable.byContradiction fun sent => Nat.ne_of_lt lt ((first p out k).mp ⟨u, q, sent⟩)

#print axioms past
#print axioms first
#print axioms cut
end FormLang.Architecture.ServiceResidentWipe.Scrub
