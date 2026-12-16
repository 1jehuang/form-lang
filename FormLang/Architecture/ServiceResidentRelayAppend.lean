import FormLang.Architecture.ServiceResidentRelayDefs

namespace FormLang.Architecture.ServiceResidentWitnessElf.Relay
open Backend.X64
open ServicePilotWirePoll (Status)
open ServiceResidentWipe ServiceResidentBus
open Enroll (S machine)
open Done (State)
open Done.Bus (install memory merge)
open Enroll.Fabric (overlay)

theorem join (x : XSt) (ie : Bool) (st d : Status) {f : Mask.Supply} (q r : List Pulse)
    (v : State) : Relay.run x ie st d f (q ++ r) v = (do
      let (u,l) ← Relay.run x ie st d f q v
      let (w,k) ← Relay.run x ie st d f r u
      pure (w,l ++ k)) := by
  induction q generalizing v with
  | nil =>
    simp only [List.nil_append, Relay.run, bind, Option.bind]
    cases Relay.run x ie st d f r v <;> rfl
  | cons p q ih =>
    cases p with
    | cpu =>
      simp only [List.cons_append, Relay.run, ih]
      cases step x ie st d f v <;> rfl
    | io e =>
      simp only [List.cons_append, Relay.run, ih]
      cases Relay.run x ie st d f q (install (ServiceResidentDma.run resident [e] (memory v)).1 v) with
      | none => rfl
      | some a =>
        obtain ⟨u,l⟩ := a
        simp only [bind, Option.bind, pure]
        cases Relay.run x ie st d f r u <;> simp [List.append_assoc]

theorem split {x ie st d f q r w ks} (b : execute x ie st d f (q ++ r) = some (w,ks)) :
    ∃ u rs more, execute x ie st d f q = some (u,rs) ∧
      Relay.run x ie st d f r u = some (w,more) ∧ rs ++ more = ks := by
  unfold execute at b ⊢
  rw [Relay.join] at b
  cases h : Relay.run x ie st d f q (Done.Bus.beginAt x) with
  | none => simp [h] at b
  | some z =>
    obtain ⟨u,rs⟩ := z
    cases k : Relay.run x ie st d f r u with
    | none => simp [h,k] at b
    | some y =>
      obtain ⟨v,more⟩ := y
      simp [h,k] at b
      obtain ⟨rfl,rfl⟩ := b
      exact ⟨u,rs,more,rfl,k,rfl⟩

theorem continued {x ie st d f q r u rs w ks}
    (a : execute x ie st d f q = some (u,rs))
    (b : execute x ie st d f (q ++ r) = some (w,ks)) :
    ∃ more, Relay.run x ie st d f r u = some (w,more) ∧ rs ++ more = ks := by
  obtain ⟨v,ls,more,h,k,l⟩ := Relay.split b
  cases Option.some.inj (a.symm.trans h)
  exact ⟨more,k,l⟩

#print axioms Relay.join
#print axioms Relay.split
#print axioms Relay.continued
end FormLang.Architecture.ServiceResidentWitnessElf.Relay
