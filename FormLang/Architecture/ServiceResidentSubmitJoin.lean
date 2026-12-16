import FormLang.Architecture.ServiceResidentSubmitMixed

namespace FormLang.Architecture.ServiceResidentWitnessElf.Submit
open Backend.X64
open ServicePilotWirePoll (Status)
open Sys.KResident hiding store
open Enroll (S Core machine point)
open ServiceResidentPacked (store write base place)

open ServiceResidentWipe ServiceResidentBus
open Enroll.Fabric (overlay)

theorem mixed_append (st d : Status) (q r : List Pulse) (s : S) :
    mixed st d (q ++ r) s = (do
      let (u,l) ← mixed st d q s
      let (w,k) ← mixed st d r u
      pure (w,l ++ k)) := by
  induction q generalizing s with
  | nil =>
    simp only [List.nil_append, mixed, bind, Option.bind]
    cases mixed st d r s <;> rfl
  | cons p q ih =>
    cases p with
    | cpu =>
      simp only [List.cons_append, mixed, ih]
      cases step st d s <;> rfl
    | io e =>
      simp only [List.cons_append, mixed, ih]
      cases mixed st d q (overlay (ServiceResidentDma.run resident [e] (Prime.image s.base.m.mem)).1 s) with
      | none => rfl
      | some a =>
        obtain ⟨u,l⟩ := a
        simp only [bind, Option.bind, pure]
        cases mixed st d r u <;> simp [List.append_assoc]

theorem mixed_split {st d q r s v l} (ok : mixed st d (q ++ r) s = some (v,l)) :
    ∃ u a b, mixed st d q s = some (u,a) ∧ mixed st d r u = some (v,b) ∧ l = a ++ b := by
  rw [mixed_append] at ok
  cases h : mixed st d q s with
  | none => simp [h] at ok
  | some z =>
    obtain ⟨u,a⟩ := z
    cases k : mixed st d r u with
    | none => simp [h,k] at ok
    | some y =>
      obtain ⟨w,b⟩ := y
      simp [h,k] at ok
      obtain ⟨rfl,rfl⟩ := ok
      exact ⟨u,a,b,rfl,k,rfl⟩

#print axioms mixed_append
#print axioms mixed_split

end FormLang.Architecture.ServiceResidentWitnessElf.Submit
