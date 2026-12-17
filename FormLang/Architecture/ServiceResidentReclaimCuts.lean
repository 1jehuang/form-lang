import FormLang.Architecture.ServiceResidentReclaimRun

namespace FormLang.Architecture.ServiceResidentWitnessElf.Reclaim
open Backend.X64
open Dispatch.Low (Hit Stable touch)
open Gate (S)
open Packet (Code)
open ServiceResidentReset (address Stack Warm Written Scan Ready AtRet Clean)

theorem Trail.cut {s t : S} {n k : Nat} (a : Trail n s t) (le : k ≤ n) :
    ∃ v, Trail k s v ∧ Trail (n-k) v t := by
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

private theorem stopped {s t : S} {n k : Nat} (h : run n s = some t)
    (out : exit t.pc) (lt : n < k) : run k s = none := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt lt
  rw [Nat.add_assoc, run_add, h]
  change run (d+1) t = none
  rw [run, step, ite_eq_left out]
  rfl

theorem Trail.first {s t : S} {n : Nat} (a : Trail n s t) (out : exit t.pc) (k : Nat) :
    (Reclaim.run k s ≠ none ↔ k ≤ n) ∧ ((∃ v, Reclaim.run k s = some v ∧ exit v.pc) ↔ k = n) ∧
    ∀ v, Reclaim.run k s = some v → Trail k s v ∧ Trail (n-k) v t := by
  have bound : Reclaim.run k s ≠ none ↔ k ≤ n := by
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
    obtain ⟨u, left, right⟩ := a.cut (Nat.le_of_lt lt)
    cases Option.some.inj (left.run.symm.trans hv)
    cases diff : n - k with
    | zero => omega
    | succ d =>
      rw [diff] at right
      exact (show Safe v from right.1).inside e
  · rintro rfl
    exact ⟨t, a.run, out⟩
  · intro v hv
    obtain ⟨u, left, right⟩ := a.cut (bound.mp (by rw [hv]; exact nofun))
    cases Option.some.inj (left.run.symm.trans hv)
    exact ⟨left, right⟩

#print axioms Trail.cut
#print axioms Trail.first

end FormLang.Architecture.ServiceResidentWitnessElf.Reclaim
