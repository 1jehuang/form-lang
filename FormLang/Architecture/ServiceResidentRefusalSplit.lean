import FormLang.Architecture.ServiceResidentRefusalRun

namespace FormLang.Architecture.ServiceResidentWitnessElf.Refusal
open Backend.X64
open ServicePilotLiveDecode (bytes)
open ServicePilotWirePoll (Status)
open ServiceResidentWipe
open Sys.KResident (Entry)
open Packet (Code)

theorem run_add (x : XSt) (ie : Bool) (st d : Status) (f : Mask.Supply) (n k : Nat) (s : State) :
    run x ie st d f (n+k) s = (run x ie st d f n s).bind (run x ie st d f k) := by
  induction n generalizing s with
  | zero => rw [Nat.zero_add, run]; rfl
  | succ n ih =>
    rw [Nat.succ_add, run, run]
    cases step x ie st d f s with
    | none => rfl
    | some t => exact ih t

theorem link {x ie st d f n k s t u} (a : run x ie st d f n s = some t)
    (b : run x ie st d f k t = some u) : run x ie st d f (n+k) s = some u := by
  rw [run_add, a]
  exact b

private theorem bound {x ie st d f n s t} (path : run x ie st d f n s = some t)
    (out : Terminal t) (k : Nat) : run x ie st d f k s ≠ none ↔ k ≤ n := by
  have halt : step x ie st d f t = none := by
    cases t with
    | send | fault => contradiction
    | ack v =>
      have h : Echo.exit v.pc := Or.inr out
      rw [step, Echo.step, ite_eq_left h]
      rfl
    | post v =>
      have last := (Done.first (x := x) (ie := ie) (st := st) (d := d) (f := f)
        (n := 0) (s := v) (t := v) rfl out).2.1 1 (by decide)
      rw [Done.runAt] at last
      rw [step]
      cases hs : Done.stepAt x ie st d f v with
      | none => rfl
      | some u => rw [hs] at last; contradiction
  constructor
  · intro live
    apply Nat.le_of_not_lt
    intro gt
    apply live
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_lt gt
    rw [Nat.add_assoc, run_add, path]
    change run x ie st d f (j+1) t = none
    rw [run, halt]
    rfl
  · intro le h
    rw [← Nat.add_sub_of_le le, run_add, h] at path
    contradiction

theorem first {x ie st d f n s t} (path : run x ie st d f n s = some t) (out : Terminal t) (k : Nat) :
    (run x ie st d f k s ≠ none ↔ k ≤ n) ∧
    ((∃ u, run x ie st d f k s = some u ∧ Terminal u) ↔ k = n) ∧
    ∀ u, run x ie st d f k s = some u → run x ie st d f (n-k) u = some t := by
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

#print axioms run_add
#print axioms link
#print axioms first
end FormLang.Architecture.ServiceResidentWitnessElf.Refusal
