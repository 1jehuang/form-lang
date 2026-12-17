import FormLang.Architecture.ServiceResidentEchoRun

namespace FormLang.Architecture.ServiceResidentWitnessElf.Echo
open Backend.X64
open Dispatch.Low (touch)
open Packet (Code)
open Scrub.Low (byte)
open Sys.KResident (Entry)
open ServicePilotWirePoll (Status)

theorem Trail.cut {st d} {s t : S} {n k : Nat} (a : Trail st d n s t) (le : k ≤ n) :
    ∃ v, Trail st d k s v ∧ Trail st d (n-k) v t := by
  induction k generalizing n s with
  | zero => exact ⟨s, rfl, a⟩
  | succ k ih =>
    cases n with
    | zero => omega
    | succ n =>
      obtain ⟨ok, u, hu, tail⟩ := a
      obtain ⟨v, left, right⟩ := ih tail (Nat.le_of_succ_le_succ le)
      rw [Nat.succ_sub_succ_eq_sub]
      exact ⟨v, ⟨ok, u, hu, left⟩, right⟩

private theorem stopped {st d : Status} {s t : S} {n k : Nat} (h : run st d n s = some t)
    (out : exit t.pc) (lt : n < k) : run st d k s = none := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_lt lt
  rw [Nat.add_assoc, run_add, h]
  change run st d (j+1) t = none
  rw [run, step, ite_eq_left out]
  rfl

theorem Trail.first {st d} {s t : S} {n : Nat} (a : Trail st d n s t) (out : exit t.pc) (k : Nat) :
    (Echo.run st d k s ≠ none ↔ k ≤ n) ∧ ((∃ v, Echo.run st d k s = some v ∧ exit v.pc) ↔ k = n) ∧
    ∀ v, Echo.run st d k s = some v → Trail st d k s v ∧ Trail st d (n-k) v t := by
  have bound : Echo.run st d k s ≠ none ↔ k ≤ n := by
    constructor
    · exact fun h => Nat.le_of_not_gt fun lt => h (stopped a.run out lt)
    · intro le
      obtain ⟨_, left, _⟩ := a.cut le
      rw [left.run]
      exact nofun
  refine ⟨bound, ⟨?_, ?_⟩, ?_⟩
  · rintro ⟨v, hv, e⟩
    apply Nat.le_antisymm (bound.mp (by rw [hv]; exact nofun))
    apply Nat.le_of_not_gt
    intro lt
    exact (show Echo.run st d n s ≠ none by rw [a.run]; exact nofun) (stopped hv e lt)
  · rintro rfl
    exact ⟨t, a.run, out⟩
  · intro v hv
    obtain ⟨u, left, right⟩ := a.cut (bound.mp (by rw [hv]; exact nofun))
    cases Option.some.inj (left.run.symm.trans hv)
    exact ⟨left, right⟩

#print axioms Trail.cut
#print axioms Trail.first

end FormLang.Architecture.ServiceResidentWitnessElf.Echo
