import FormLang.Architecture.ServiceResidentDoneRun

namespace FormLang.Architecture.ServiceResidentWitnessElf.Done
open Backend.X64 Sys.KResident
open ServicePilotWirePoll (Status)
open Enroll (S Core machine point)

variable {st : Status} {n k : Nat} {s t : S}

theorem Trail.cut (h : Trail st n s t) (k : Nat) (le : k ≤ n) :
    ∃ v, Trail st k s v ∧ Trail st (n-k) v t := by
  induction k generalizing n s with
  | zero => exact ⟨s, rfl, h⟩
  | succ k ih =>
    cases n with
    | zero => exact False.elim (Nat.not_succ_le_zero k le)
    | succ n =>
      obtain ⟨ok,u,go,rest⟩ := h
      obtain ⟨v,left,right⟩ := ih rest (Nat.le_of_succ_le_succ le)
      rw [Nat.succ_sub_succ_eq_sub]
      exact ⟨v, ⟨ok,u,go,left⟩, right⟩

theorem past (p : run st n s = some t) (stop : t.pc = 0x11e450) (lt : n < k) :
    run st k s = none := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le lt
  rw [Nat.succ_add, ← Nat.add_succ, run_add, p]
  change run st (d+1) t = none
  have halt : step st t = none := by unfold step; rw [ite_eq_left stop]
  rw [run, halt]
  rfl

theorem exact_iff (p : run st n s = some t) (stop : t.pc = 0x11e450) (k : Nat) :
    run st k s ≠ none ↔ k ≤ n := by
  constructor
  · intro live
    exact Nat.le_of_not_gt fun lt => live (past p stop lt)
  · intro le dead
    rw [← Nat.add_sub_of_le le, run_add, dead] at p
    contradiction

#print axioms Trail.cut
#print axioms past
#print axioms exact_iff

end FormLang.Architecture.ServiceResidentWitnessElf.Done
