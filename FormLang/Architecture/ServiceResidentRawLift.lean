import FormLang.Architecture.ServiceResidentRawScript

namespace FormLang.Architecture.ServiceResident.Raw
open Sys.KResident ServiceResidentWitnessElf

private theorem prefixScript {ram x f h input output bs rs es s y k}
    (run : Online ram x f h input output bs rs es s y k) :
    ∃ pre, Boundary h bs s pre ∧ ∀ {n ops tag}, Script h s n ops tag →
      Start (bs.length + n) (pre ++ ops) tag := by
  induction run with
  | start _ valid =>
    refine ⟨_, Raw.init h, ?_⟩
    intro n ops tag a
    rw [List.length_nil, Nat.zero_add]
    exact .good valid a
  | next _ turn ih =>
    obtain ⟨pre, boundary, extend⟩ := ih
    refine ⟨_, boundary.next _, ?_⟩
    intro n ops tag a
    rw [List.length_append, List.length_singleton, Nat.add_assoc, Nat.one_add, List.append_assoc]
    exact extend (.next turn.valid a)

/-- Extend the projected schedule, without asserting execution of the suffix. -/
theorem lift {ram x f h status bs es s y k i front}
    (c : ResidentPoll.Cursor ram x f h status bs es s y k i front)
    (eq : Traffic.schedule h bs = front ++ Abort.drain s) {n ops tag}
    (a : Script h s n ops tag) : Start (bs.length + n) (front ++ ops) tag := by
  obtain ⟨_, _, _, run, _⟩ := c.online
  obtain ⟨pre, boundary, extend⟩ := prefixScript run
  have same : pre = front := List.append_cancel_right (boundary.close.symm.trans eq)
  rw [← same]
  exact extend a

#print axioms lift
end FormLang.Architecture.ServiceResident.Raw
