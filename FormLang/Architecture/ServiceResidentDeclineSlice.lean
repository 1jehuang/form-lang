import FormLang.Architecture.ServiceResidentSubmitOpening

namespace FormLang.Architecture.ServiceResidentWitnessElf.Submit
open Backend.X64
open ServicePilotWirePoll (Status)
open Sys.KResident hiding store
open Enroll (S Core machine point)
open ServiceResidentPacked (store write base place)

open Traffic (Walk Poll receive)
open ServiceResident.Raw (Follows Oversize)

private theorem completed {st i j ops moved} (w : Walk st i ops j true moved) : moved = ops := by
  induction ops generalizing i moved with
  | nil => cases w; rfl
  | cons op ops ih =>
    cases w with
    | move _ next => exact congrArg (op :: ·) (ih next)

theorem attempt (st : Status) (i : Nat) (xs : Bytes) :
    (∃ j, Walk st i (receive xs) j true (receive xs)) ∨
    ∃ j pre v tail, xs = pre ++ v::tail ∧ Walk st i (receive xs) j false (receive pre) := by
  obtain ⟨moved, w, _⟩ := Traffic.bounded_walk st i (Traffic.receive_fixed xs)
  generalize ServicePilotWirePoll.Result.success _ = ok at w
  cases ok with
  | true =>
    rw [completed w] at w
    exact .inl ⟨_, w⟩
  | false =>
    obtain ⟨_, _, _, split, _⟩ := w.failed
    obtain ⟨pre, rest, eq, rfl, suffix⟩ := List.map_eq_append_iff.mp split
    obtain ⟨v, tail, rfl, _⟩ := List.map_eq_cons_iff.mp suffix
    exact .inr ⟨_, pre, v, tail, eq, w⟩

theorem «partial» {st i j} {xs pre : Bytes} (w : Walk st i (receive xs) j false (receive pre)) :
    ∃ k v tail, xs = pre ++ v::tail ∧ Walk st i (receive pre) k true (receive pre) ∧
      Poll st k (.rx v) j false := by
  obtain ⟨k, op, _, split, front, stop⟩ := w.failed
  obtain ⟨ys, rest, eq, prefixEq, suffix⟩ := List.map_eq_append_iff.mp split
  obtain ⟨v, tail, rfl, rfl, _⟩ := List.map_eq_cons_iff.mp suffix
  have same : ys = pre := by
    simpa [receive, Function.comp_def, Traffic.Op.byte] using congrArg (List.map Traffic.Op.byte) prefixEq
  exact ⟨k, v, tail, same ▸ eq, front, stop⟩

#print axioms attempt
#print axioms «partial»
end FormLang.Architecture.ServiceResidentWitnessElf.Submit
