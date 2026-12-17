import FormLang.Architecture.ServiceResidentAdvanceRun

namespace FormLang.Architecture.ServiceResidentWitnessElf.Advance
open Backend.X64
open ServicePilotLiveDecode (bytes)
open ServicePilotWirePoll (Status)
open ServiceResidentWipe
open Sys.KResident (Entry)
open Packet (Code)
open Sys.KReady.Progress (Call Invocation maskFlag Fragment Round)
open Sys.Kernel (CUR)

private theorem bound {n s t} (path : run n s = some t)
    (out : Terminal t) (k : Nat) : run k s ≠ none ↔ k ≤ n := by
  have halt : step t = none := by
    cases t with
    | native => contradiction
    | caller v =>
      change exit v.pc at out
      rw [step, ite_eq_left out]
    | gate v =>
      change Gate.exit v.pc at out
      rw [step, Gate.step, ite_eq_left out]
      rfl
  constructor
  · intro live
    apply Nat.le_of_not_lt
    intro gt
    apply live
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_lt gt
    rw [Nat.add_assoc, run_add, path]
    change run (j+1) t = none
    rw [run, halt]
    rfl
  · intro le h
    rw [← Nat.add_sub_of_le le, run_add, h] at path
    contradiction

theorem first {n s t} (path : run n s = some t) (out : Terminal t) (k : Nat) :
    (run k s ≠ none ↔ k ≤ n) ∧
    ((∃ u, run k s = some u ∧ Terminal u) ↔ k = n) ∧
    ∀ u, run k s = some u → run (n-k) u = some t := by
  have le := bound path out k
  refine ⟨le, ⟨?_, ?_⟩, ?_⟩
  · rintro ⟨u, h, done⟩
    exact Nat.le_antisymm (le.mp (by simp [h]))
      ((bound h done n).mp (by simp [path]))
  · rintro rfl
    exact ⟨t, path, out⟩
  · intro u h
    have hk := le.mp (by simp [h])
    rw [← Nat.add_sub_of_le hk, run_add, h] at path
    exact path

theorem unique {n m s t u} (p : run n s = some t) (tp : Terminal t)
    (q : run m s = some u) (tq : Terminal u) : n = m ∧ t = u := by
  have h := (first q tq n).2.1.mp ⟨t, p, tp⟩
  subst m
  exact ⟨rfl, Option.some.inj (p.symm.trans q)⟩

#print axioms first
#print axioms unique
end FormLang.Architecture.ServiceResidentWitnessElf.Advance
