import FormLang.Architecture.ServiceResidentDeclineSequence

namespace FormLang.Architecture.ServiceResidentWitnessElf.Submit
open Backend.X64
open ServicePilotWirePoll (Status)
open Sys.KResident hiding store
open Enroll (S Core machine point)
open ServiceResidentPacked (store write base place)

open Traffic (Walk Poll receive)
open ServiceResident.Raw (Follows Oversize)
open ServiceResidentBus

theorem decline_append (x : XSt) (ie : Bool) (st d : Status) (f : Mask.Supply)
    (q r l p : List Pulse) : decline x ie st d f q r (l ++ p) = (do
      let (u, rs) ← decline x ie st d f q r l
      let (w, k) ← Done.Bus.run x ie st d f p u
      pure (w, rs ++ k)) := by
  unfold decline
  cases execute x ie st d f q r with
  | none => rfl
  | some z =>
    obtain ⟨v, log⟩ := z
    simp only [Option.bind_eq_bind, Option.bind_some]
    split
    · rw [Done.Bus.join]
      cases Done.Bus.run x ie st d f l (Done.hand ie v) with
      | none => rfl
      | some y =>
        obtain ⟨u, rs⟩ := y
        simp only [Option.bind_eq_bind, pure, Option.bind]
        cases Done.Bus.run x ie st d f p u <;> simp [List.append_assoc]
    · rfl

theorem continued {x ie st d f q r l p u rs w ks}
    (a : decline x ie st d f q r l = some (u, rs))
    (b : decline x ie st d f q r (l ++ p) = some (w, ks)) :
    ∃ more, Done.Bus.run x ie st d f p u = some (w, more) ∧ rs ++ more = ks := by
  rw [decline_append, a] at b
  cases h : Done.Bus.run x ie st d f p u with
  | none => simp [h] at b
  | some y =>
    obtain ⟨v, more⟩ := y
    simp [h] at b
    obtain ⟨rfl, rfl⟩ := b
    exact ⟨more, rfl, rfl⟩

#print axioms decline_append
#print axioms continued

end FormLang.Architecture.ServiceResidentWitnessElf.Submit
