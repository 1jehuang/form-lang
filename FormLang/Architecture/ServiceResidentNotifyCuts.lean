import FormLang.Architecture.ServiceResidentNotifyRun

namespace FormLang.Architecture.ServiceResidentWitnessElf.Notify
open Backend.X64
open ServicePilotWirePoll (Status)
open Enroll (S Core machine point)
open Packet (Code)
open Done (attempted wrote Delivered price)
open Sys.KResident (putLE Entry)

theorem Trail.cut {st n s t} (h : Trail st n s t) (k : Nat) (le : k ≤ n) :
    ∃ v, Trail st k s v ∧ Trail st (n-k) v t := by
  induction k generalizing n s with
  | zero => exact ⟨s, rfl, h⟩
  | succ k ih =>
    cases n with
    | zero => omega
    | succ n =>
      obtain ⟨a,u,b,c⟩ := h
      obtain ⟨v,d,e⟩ := ih c (Nat.le_of_succ_le_succ le)
      exact ⟨v, ⟨a,u,b,d⟩, by rw [Nat.succ_sub_succ_eq_sub]; exact e⟩

private theorem bound {st n s t} (p : run st n s = some t) (stop : exit t.pc)
    {k : Nat} (ok : run st k s ≠ none) : k ≤ n := by
  apply Nat.le_of_not_lt
  intro h
  obtain ⟨d,hd⟩ := Nat.exists_eq_add_of_le (show n+1 ≤ k by omega)
  have stuck : step st t = none := by unfold step; rw [ite_eq_left stop]
  apply ok
  rw [hd, Nat.add_assoc, Nat.add_comm 1 d, run_add, p]
  change run st (d+1) t = none
  rw [run, stuck]
  rfl

theorem first {st n s t} (p : run st n s = some t) (stop : exit t.pc) (k : Nat) :
    (run st k s ≠ none ↔ k ≤ n) ∧ ((∃ u, run st k s = some u ∧ exit u.pc) ↔ k = n) ∧
    ∀ u, run st k s = some u → run st (n-k) u = some t := by
  have splitRun (le : k ≤ n) : (run st k s).bind (run st (n-k)) = some t := by
    rw [← run_add, Nat.add_sub_of_le le, p]
  refine ⟨⟨bound p stop, ?_⟩, ⟨?_, ?_⟩, ?_⟩
  · intro le h
    have q := splitRun le
    rw [h] at q
    cases q
  · rintro ⟨u,q,e⟩
    exact Nat.le_antisymm (bound p stop (by rw [q]; nofun)) (bound q e (by rw [p]; nofun))
  · rintro rfl
    exact ⟨t,p,stop⟩
  · intro u q
    have r := splitRun (bound p stop (by rw [q]; nofun))
    rw [q] at r
    exact r

#print axioms Trail.cut
#print axioms first

end FormLang.Architecture.ServiceResidentWitnessElf.Notify
