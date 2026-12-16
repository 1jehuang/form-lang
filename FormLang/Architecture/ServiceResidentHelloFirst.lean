import FormLang.Architecture.ServiceResidentHelloChain

namespace FormLang.Architecture.ServiceResidentWitnessElf.Hello
open ServiceResidentWipe

private theorem pastDone {x ie st n s t} (path : runAt x ie st n s = some t)
    (out : Done t) (k : Nat) (gt : n < k) : runAt x ie st k s = none := by
  have halt : stepAt x ie st t = none := by
    cases t with
    | setup _ => exact False.elim out
    | serial p u =>
      have stop : stopped u.pc := Or.inl out
      rw [stepAt, step, ite_eq_left stop]
      rfl
    | scrub p u v =>
      rw [stepAt, Scrub.after_out (s := v) out]
      rfl
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt gt
  rw [Nat.add_assoc, runAt_add, path]
  change runAt x ie st (d+1) t = none
  rw [runAt, halt]
  rfl

theorem first {x ie st n s t} (path : runAt x ie st n s = some t) (out : Done t) :
    (∀ k, (∃ u, runAt x ie st k s = some u ∧ Done u) ↔ k = n) ∧
    (∀ k, n < k → runAt x ie st k s = none) ∧
    (∀ k, k ≤ n → ∃ u, runAt x ie st k s = some u ∧
      runAt x ie st (n-k) u = some t ∧ (k < n → ¬Done u)) := by
  refine ⟨?_, pastDone path out, ?_⟩
  · intro k
    constructor
    · rintro ⟨u, hu, done⟩
      rcases Nat.lt_trichotomy k n with lt | eq | gt
      · rw [pastDone hu done n lt] at path
        contradiction
      · exact eq
      · rw [pastDone path out k gt] at hu
        contradiction
    · rintro rfl
      exact ⟨t, path, out⟩
  · intro k le
    have cut := path
    rw [← Nat.add_sub_of_le le, runAt_add] at cut
    cases hu : runAt x ie st k s with
    | none => rw [hu] at cut; contradiction
    | some u =>
      rw [hu] at cut
      refine ⟨u, rfl, cut, ?_⟩
      intro lt done
      rw [pastDone hu done n lt] at path
      contradiction

#print axioms first
end FormLang.Architecture.ServiceResidentWitnessElf.Hello
