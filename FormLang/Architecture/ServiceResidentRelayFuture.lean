import FormLang.Architecture.ServiceResidentRelayStage

namespace FormLang.Architecture.ServiceResidentWitnessElf.Relay
open Backend.X64
open ServicePilotWirePoll (Status)
open ServiceResidentWipe ServiceResidentBus
open Enroll (S machine)
open Done (State)
open Done.Bus (install memory merge)
open Enroll.Fabric (overlay)

private theorem doneOne (x ie st d f s) :
    Done.runAt x ie st d f 1 s = Done.stepAt x ie st d f s := by
  rw [Done.runAt]
  cases Done.stepAt x ie st d f s <;> rfl

private theorem submitOne (st d s) : Submit.run st d 1 s = Submit.step st d s := by
  rw [Submit.run]
  cases Submit.step st d s <;> rfl

private theorem stableStep {x ie st d f s t} (p : step x ie st d f s = some t) :
    Done.reads s ≤ Done.reads t ∧ Done.cursor s ≤ Done.cursor t ∧
    ∀ (alt data : Status) (g : Mask.Supply),
      (∀ q, q < Done.reads t → alt q = st q) → (∀ q, q < Done.cursor t → data q = d q) →
      (∀ q, q ≤ Done.reads t → g q = f q) → step x ie alt data g s = some t := by
  by_cases h : ∀ a b g, step x ie a b g s = Done.stepAt x ie a b g s
  · rw [h, ← doneOne] at p
    obtain ⟨r,c,replay⟩ := Done.stable p
    refine ⟨r,c,fun a b g A B G => ?_⟩
    rw [h, ← doneOne, replay a b g A B G]
  cases s with
  | before | scrub => exact False.elim (h (fun _ _ _ => rfl))
  | active s =>
    have site : packet s.pc := by
      apply Decidable.byContradiction
      intro no
      exact h (fun _ _ _ => by rw [step, ite_eq_right no])
    rw [step, ite_eq_left site, Option.map_eq_some_iff] at p
    obtain ⟨u,e,rfl⟩ := p
    rw [← submitOne] at e
    obtain ⟨r,c,_,replay⟩ := Submit.run_effect e
    refine ⟨r,c,fun a b g A B _ => ?_⟩
    rw [step, ite_eq_left site, ← submitOne, replay a b (fun q _ => A q) (fun q _ => B q)]
    rfl

/-- Replay depends only on consumed status and data, plus IRQs through the
final read index, including index zero for arbitrary parked starts. -/
theorem stable {x ie st d f n s t} (p : cpu x ie st d f n s = some t) :
    Done.reads s ≤ Done.reads t ∧ Done.cursor s ≤ Done.cursor t ∧ ∀ (alt data : Status) (g : Mask.Supply),
      (∀ q, q < Done.reads t → alt q = st q) → (∀ q, q < Done.cursor t → data q = d q) →
      (∀ q, q ≤ Done.reads t → g q = f q) → cpu x ie alt data g n s = some t := by
  induction n generalizing s with
  | zero =>
    rw [cpu] at p
    cases p
    exact ⟨Nat.le_refl _,Nat.le_refl _,fun _ _ _ _ _ _ => rfl⟩
  | succ n ih =>
    rw [cpu] at p
    cases e : step x ie st d f s with
    | none => rw [e] at p; contradiction
    | some u =>
      rw [e] at p
      obtain ⟨a,b,first⟩ := stableStep e
      obtain ⟨c,k,rest⟩ := ih (s := u) p
      refine ⟨Nat.le_trans a c,Nat.le_trans b k,fun alt data g A B G => ?_⟩
      rw [cpu,first alt data g (fun q l => A q (Nat.lt_of_lt_of_le l c))
        (fun q l => B q (Nat.lt_of_lt_of_le l k)) (fun q l => G q (Nat.le_trans l c))]
      exact rest alt data g A B G

#print axioms stable
end FormLang.Architecture.ServiceResidentWitnessElf.Relay
