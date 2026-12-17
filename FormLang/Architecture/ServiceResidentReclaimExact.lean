import FormLang.Architecture.ServiceResidentReclaimPath

namespace FormLang.Architecture.ServiceResidentWitnessElf.Reclaim
open Backend.X64
open Dispatch.Low (Hit Stable touch)
open Gate (S)
open Packet (Code)
open ServiceResidentReset (address Stack Warm Written Scan Ready AtRet Clean)

theorem Path.cut {x n s t k} (a : Path x n s t) (le : k ≤ n) :
    ∃ v, Path x k s v ∧ Path x (n-k) v t := by
  induction k generalizing n s with
  | zero => exact ⟨s, ⟨rfl, a.frame⟩, a⟩
  | succ k ih =>
    cases n with
    | zero => exact absurd le (Nat.not_succ_le_zero k)
    | succ n =>
      obtain ⟨f, ok, u, hu, tail⟩ := a
      obtain ⟨v, left, right⟩ := ih tail (Nat.le_of_succ_le_succ le)
      rw [Nat.succ_sub_succ_eq_sub]
      exact ⟨v, ⟨f, ok, u, hu, left⟩, right⟩

private theorem pastStop {s t : S} {n k : Nat} (h : drive n s = some t)
    (out : stop t.pc) (lt : n < k) : drive k s = none := by
  induction n generalizing k s with
  | zero =>
    cases Option.some.inj h
    have halt : advance t = none := by
      unfold advance
      rcases out with e | e <;> rw [e] <;> rfl
    cases k with
    | zero => exact absurd lt (Nat.lt_irrefl _)
    | succ => rw [drive, halt]; rfl
  | succ n ih =>
    cases k with
    | zero => exact absurd lt (Nat.not_lt_zero _)
    | succ k =>
      rw [drive] at h ⊢
      cases e : advance s with
      | none => rfl
      | some v =>
        rw [e] at h
        exact ih h (Nat.lt_of_succ_lt_succ lt)

theorem Path.first {x n s t} (a : Path x n s t) (out : stop t.pc) (k : Nat) :
    (Reclaim.drive k s ≠ none ↔ k ≤ n) ∧ ((∃ v, Reclaim.drive k s = some v ∧ stop v.pc) ↔ k = n) ∧
    ∀ v, Reclaim.drive k s = some v → Path x k s v ∧ Path x (n-k) v t := by
  have bound : Reclaim.drive k s ≠ none ↔ k ≤ n := by
    constructor
    · exact fun h => Nat.le_of_not_gt fun lt => h (pastStop a.drive out lt)
    · intro le
      obtain ⟨_, left, _⟩ := a.cut le
      rw [left.drive]
      exact nofun
  refine ⟨bound, ⟨?_, ?_⟩, ?_⟩
  · rintro ⟨v, hv, e⟩
    apply Nat.le_antisymm (bound.mp (by rw [hv]; exact nofun))
    exact Nat.le_of_not_gt fun lt => absurd (pastStop hv e lt) (by rw [a.drive]; exact nofun)
  · rintro rfl
    exact ⟨t, a.drive, out⟩
  · intro v hv
    obtain ⟨u, left, right⟩ := a.cut (bound.mp (by rw [hv]; exact nofun))
    cases Option.some.inj (left.drive.symm.trans hv)
    exact ⟨left, right⟩

#print axioms Path.cut
#print axioms Path.first

end FormLang.Architecture.ServiceResidentWitnessElf.Reclaim
