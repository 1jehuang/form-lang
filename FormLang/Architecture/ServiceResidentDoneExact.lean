import FormLang.Architecture.ServiceResidentDoneChain

namespace FormLang.Architecture.ServiceResidentWitnessElf.Done
open Backend.X64 Sys.KResident
open ServicePilotWirePoll (Status)
open Enroll (S Core machine point)
open ServiceResidentWipe

private theorem pastDone {x ie st d f n s t} (path : runAt x ie st d f n s = some t)
    (out : Terminal t) (k : Nat) (gt : n < k) : runAt x ie st d f k s = none := by
  have halt : stepAt x ie st d f t = none := by
    cases t with
    | before h =>
      have last := (Enroll.first (x := x) (ie := ie) (st := st) (d := d) (s := h) (n := 0)
        (t := h) rfl out).2.1 1 (by decide)
      rw [Enroll.runAt] at last
      rw [stepAt]
      cases hs : Enroll.stepAt x ie st d h with
      | none => rfl
      | some u => rw [hs] at last; contradiction
    | active v =>
      change v.pc = 0x11e4c0 at out
      rw [stepAt, tick, Mask.advance, Mask.step, out]
      rfl
    | scrub v w =>
      rw [stepAt, Scrub.after_out (s := w) out]
      rfl
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_lt gt
  rw [Nat.add_assoc, runAt_add, path]
  change runAt x ie st d f (j+1) t = none
  rw [runAt, halt]
  rfl

theorem first {x ie st d f n s t} (path : runAt x ie st d f n s = some t) (out : Terminal t) :
    (∀ k, (∃ u, runAt x ie st d f k s = some u ∧ Terminal u) ↔ k = n) ∧
    (∀ k, n < k → runAt x ie st d f k s = none) ∧
    (∀ k, k ≤ n → ∃ u, runAt x ie st d f k s = some u ∧
      runAt x ie st d f (n-k) u = some t ∧ (k < n → ¬Terminal u)) := by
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
    cases hu : runAt x ie st d f k s with
    | none => rw [hu] at cut; contradiction
    | some u =>
      rw [hu] at cut
      refine ⟨u, rfl, cut, ?_⟩
      intro lt done
      rw [pastDone hu done n lt] at path
      contradiction

#print axioms first
end FormLang.Architecture.ServiceResidentWitnessElf.Done
