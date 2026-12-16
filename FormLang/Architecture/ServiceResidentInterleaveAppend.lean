import FormLang.Architecture.ServiceResidentInterleaveDefs

namespace FormLang.Architecture.ServiceResidentWitnessElf.Done.Bus
open Backend.X64
open ServicePilotWirePoll (Status)
open ServiceResidentWipe ServiceResidentBus
open BootByteWalk (Bytes)
open Nonce.Shared (backing fill blend)
open Enroll (S Core machine point)
open Enroll.Fabric (overlay)

theorem join (x : XSt) (ie : Bool) (st d : Status) {f : Mask.Supply} (q r : List ServiceResidentBus.Pulse)
    (v : State) : Bus.run x ie st d f (q ++ r) v = (do
      let (u,l) ← Bus.run x ie st d f q v
      let (w,k) ← Bus.run x ie st d f r u
      pure (w,l ++ k)) := by
  induction q generalizing v with
  | nil =>
    simp only [List.nil_append, Bus.run, bind, Option.bind]
    cases Bus.run x ie st d f r v <;> rfl
  | cons p q ih =>
    cases p with
    | cpu =>
      simp only [List.cons_append, Bus.run, ih]
      cases stepAt x ie st d f v <;> rfl
    | io e =>
      simp only [List.cons_append, Bus.run, ih]
      cases Bus.run x ie st d f q (install (ServiceResidentDma.run resident [e] (memory v)).1 v) with
      | none => rfl
      | some a =>
        obtain ⟨u,l⟩ := a
        simp only [bind, Option.bind, pure]
        cases Bus.run x ie st d f r u <;> simp [List.append_assoc]

theorem failed {x ie st d f q} (h : execute x ie st d f q = none)
    (r : List ServiceResidentBus.Pulse) : execute x ie st d f (q ++ r) = none := by
  unfold execute at h ⊢
  rw [Bus.join, h]
  rfl

theorem split {x ie st d f q r v l} (ok : execute x ie st d f (q ++ r) = some (v,l)) :
    ∃ u a b, execute x ie st d f q = some (u,a) ∧
      Bus.run x ie st d f r u = some (v,b) ∧ l = a ++ b := by
  unfold execute at ok ⊢
  rw [Bus.join] at ok
  cases h : Bus.run x ie st d f q (beginAt x) with
  | none => simp [h] at ok
  | some z =>
    obtain ⟨u,a⟩ := z
    cases k : Bus.run x ie st d f r u with
    | none => simp [h,k] at ok
    | some y =>
      obtain ⟨w,b⟩ := y
      simp [h,k] at ok
      obtain ⟨rfl,rfl⟩ := ok
      exact ⟨u,a,b,rfl,k,rfl⟩

#print axioms Bus.join
#print axioms Bus.failed
#print axioms Bus.split
end FormLang.Architecture.ServiceResidentWitnessElf.Done.Bus
