import FormLang.Architecture.ServiceResidentScrubBefore
import FormLang.Architecture.ServiceResidentScrubCut

namespace FormLang.Architecture.ServiceResidentWipe.Scrub

theorem after_out {s : S} (sent : s.out ≠ none) (code : Source) (rd : Reader) :
    step code rd s = none := by
  unfold step
  cases fetch (code s.stores) s.pc with
  | none => rfl
  | some pair => exact halted sent rd pair.1 pair.2

/-- Exact executable prefixes in the resident fixed instruction projection. -/
theorem last_cut {code rd n s t} (path : run code rd n s = some t)
    (endAt : step code rd t = none) :
    (∀ k, (∃ u, run code rd k s = some u) ↔ k ≤ n) ∧
    (∀ k u, run code rd k s = some u → u.out ≠ none → k = n ∧ u = t) := by
  constructor
  · intro k
    constructor
    · rintro ⟨u, q⟩
      by_cases silent : t.out = none
      · exact ((blocked path silent endAt).1 k u q).1
      · apply Nat.le_of_not_gt
        intro gt
        rw [past path silent k gt] at q
        contradiction
    · intro le
      have split := run_add code rd k (n-k) s
      rw [Nat.add_sub_of_le le, path] at split
      cases q : run code rd k s with
      | none => rw [q] at split; cases split
      | some u => exact ⟨u, rfl⟩
  · intro k u q sent
    by_cases silent : t.out = none
    · exact (sent ((blocked path silent endAt).1 k u q).2).elim
    · have eq := (first path silent k).mp ⟨u, q, sent⟩
      subst k
      exact ⟨rfl, Option.some.inj (q.symm.trans path)⟩

#print axioms after_out
#print axioms last_cut
end FormLang.Architecture.ServiceResidentWipe.Scrub
