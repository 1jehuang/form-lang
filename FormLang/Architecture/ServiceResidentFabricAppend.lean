import FormLang.Architecture.ServiceResidentFabricDefs

namespace FormLang.Architecture.ServiceResidentWitnessElf.Enroll.Fabric
open Backend.X64
open ServicePilotWirePoll (Status)
open ServiceResidentWipe ServiceResidentBus
open BootByteWalk (Bytes)
open Nonce.Shared (backing fill blend)

theorem join (x : XSt) (ie : Bool) (st d : Status) (q r : List ServiceResidentBus.Pulse)
    (v : State) : Fabric.run x ie st d (q ++ r) v = (do
      let (u,l) ← Fabric.run x ie st d q v
      let (w,k) ← Fabric.run x ie st d r u
      pure (w,l ++ k)) := by
  induction q generalizing v with
  | nil =>
    simp only [List.nil_append, Fabric.run, bind, Option.bind]
    cases Fabric.run x ie st d r v <;> rfl
  | cons p q ih =>
    cases p with
    | cpu =>
      simp only [List.cons_append, Fabric.run, ih]
      cases stepAt x ie st d v <;> rfl
    | io e =>
      simp only [List.cons_append, Fabric.run, ih]
      cases Fabric.run x ie st d q (install (ServiceResidentDma.run resident [e] (memory v)).1 v) with
      | none => rfl
      | some a =>
        obtain ⟨u,l⟩ := a
        simp only [bind, Option.bind, pure]
        cases Fabric.run x ie st d r u <;> simp [List.append_assoc]

theorem failed {x ie st d q} (h : execute x ie st d q = none)
    (r : List ServiceResidentBus.Pulse) : execute x ie st d (q ++ r) = none := by
  unfold execute at h ⊢
  rw [Fabric.join, h]
  rfl

theorem split {x ie st d q r v l} (ok : execute x ie st d (q ++ r) = some (v,l)) :
    ∃ u a b, execute x ie st d q = some (u,a) ∧
      Fabric.run x ie st d r u = some (v,b) ∧ l = a ++ b := by
  unfold execute at ok ⊢
  rw [Fabric.join] at ok
  cases h : Fabric.run x ie st d q (.prior (.prior (.setup (Prime.start x)))) with
  | none => simp [h] at ok
  | some z =>
    obtain ⟨u,a⟩ := z
    cases k : Fabric.run x ie st d r u with
    | none => simp [h,k] at ok
    | some y =>
      obtain ⟨w,b⟩ := y
      simp [h,k] at ok
      obtain ⟨rfl,rfl⟩ := ok
      exact ⟨u,a,b,rfl,k,rfl⟩

#print axioms Fabric.join
#print axioms Fabric.failed
#print axioms Fabric.split
end FormLang.Architecture.ServiceResidentWitnessElf.Enroll.Fabric
