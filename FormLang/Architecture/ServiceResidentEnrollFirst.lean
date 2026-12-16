import FormLang.Architecture.ServiceResidentEnrollChain

namespace FormLang.Architecture.ServiceResidentWitnessElf.Enroll
open Backend.X64 Sys.KResident
open ServicePilotWirePoll (Status)
open ServiceResidentWipe

private theorem pastDone {x ie st d n s t} (path : runAt x ie st d n s = some t)
    (out : Done t) (k : Nat) (gt : n < k) : runAt x ie st d k s = none := by
  have halt : stepAt x ie st d t = none := by
    cases t with
    | prior h =>
      have last := (Nonce.first (x := x) (ie := ie) (st := st) (d := d) (s := h) (n := 0)
        (t := h) rfl out).2.1 1 (by decide)
      rw [Nonce.runAt] at last
      rw [stepAt]
      cases hs : Nonce.stepAt x ie st d h with
      | none => rfl
      | some u => rw [hs] at last; contradiction
    | header v =>
      have stop : stopped v.pc := Or.inl out
      rw [stepAt, step, ite_eq_left stop]
      rfl
    | refusal v w =>
      rw [stepAt, Scrub.after_out (s := w) out]
      rfl
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_lt gt
  rw [Nat.add_assoc, runAt_add, path]
  change runAt x ie st d (j+1) t = none
  rw [runAt, halt]
  rfl

theorem first {x ie st d n s t} (path : runAt x ie st d n s = some t) (out : Done t) :
    (∀ k, (∃ u, runAt x ie st d k s = some u ∧ Done u) ↔ k = n) ∧
    (∀ k, n < k → runAt x ie st d k s = none) ∧
    (∀ k, k ≤ n → ∃ u, runAt x ie st d k s = some u ∧
      runAt x ie st d (n-k) u = some t ∧ (k < n → ¬Done u)) := by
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
    cases hu : runAt x ie st d k s with
    | none => rw [hu] at cut; contradiction
    | some u =>
      rw [hu] at cut
      refine ⟨u, rfl, cut, ?_⟩
      intro lt done
      rw [pastDone hu done n lt] at path
      contradiction

#print axioms first
end FormLang.Architecture.ServiceResidentWitnessElf.Enroll
