import FormLang.Architecture.ServiceResidentRelayStage

namespace FormLang.Architecture.ServiceResidentWitnessElf.Relay
open Backend.X64
open ServicePilotWirePoll (Status)
open ServiceResidentWipe ServiceResidentBus
open Enroll (S machine)
open Done (State)
open Done.Bus (install memory merge)
open Enroll.Fabric (overlay)

private theorem doneStop {x ie st d f t} (out : Done.Terminal t) :
    Done.stepAt x ie st d f t = none := by
  have h := (Done.first (x := x) (ie := ie) (st := st) (d := d) (f := f)
    (n := 0) (s := t) (t := t) rfl out).2.1 1 (by decide)
  rw [Done.runAt] at h
  cases e : Done.stepAt x ie st d f t with
  | none => rfl
  | some u => rw [e] at h; contradiction

theorem stop {x ie st d f t} (out : Terminal t) : step x ie st d f t = none := by
  cases t with
  | active s =>
    change s.pc = 0x11ec40 at out
    rw [step, ite_eq_left (show packet s.pc from Or.inr out), Submit.step,
      ite_eq_left (show Submit.stopped s.pc from Or.inr out)]
    rfl
  | before h => exact @doneStop x ie st d f (.before h) out
  | scrub s w => exact @doneStop x ie st d f (.scrub s w) out

private theorem past {x ie st d f n s t} (path : cpu x ie st d f n s = some t)
    (out : Terminal t) (k : Nat) (gt : n < k) : cpu x ie st d f k s = none := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_lt gt
  rw [Nat.add_assoc, cpu_add, path]
  change cpu x ie st d f (j+1) t = none
  rw [cpu, stop out]
  rfl

theorem first {x ie st d f n s t} (path : cpu x ie st d f n s = some t) (out : Terminal t) :
    (∀ k, (∃ u, cpu x ie st d f k s = some u ∧ Terminal u) ↔ k = n) ∧
    (∀ k, n < k → cpu x ie st d f k s = none) ∧
    (∀ k, k ≤ n → ∃ u, cpu x ie st d f k s = some u ∧
      cpu x ie st d f (n-k) u = some t ∧ (k < n → ¬Terminal u)) := by
  refine ⟨?_, past path out, ?_⟩
  · intro k
    constructor
    · rintro ⟨u, hu, done⟩
      rcases Nat.lt_trichotomy k n with lt | eq | gt
      · rw [past hu done n lt] at path
        contradiction
      · exact eq
      · rw [past path out k gt] at hu
        contradiction
    · rintro rfl
      exact ⟨t, path, out⟩
  · intro k le
    have cut := path
    rw [← Nat.add_sub_of_le le, cpu_add] at cut
    cases hu : cpu x ie st d f k s with
    | none => rw [hu] at cut; contradiction
    | some u =>
      rw [hu] at cut
      refine ⟨u, rfl, cut, ?_⟩
      intro lt done
      rw [past hu done n lt] at path
      contradiction

#print axioms stop
#print axioms first
end FormLang.Architecture.ServiceResidentWitnessElf.Relay
