import FormLang.Architecture.ServiceResidentAbortPartial
import FormLang.Architecture.ServiceResidentAbortTurn
import FormLang.Architecture.ServiceResidentRawEcho

namespace FormLang.Architecture.ServiceResident.Raw
open Sys.KResident ServiceResidentWitnessElf

/-- Projected polling can stop before the echo comparison. Only operations
through the current TX are shared unconditionally with the valid turn. -/
theorem earlier {ram x f h input output bs rs es s y k b wire pre e post bad v status i j xs}
    (p : Online ram x f h input output bs rs es s y k) (ok : Batch.Valid h s b)
    (a : Abort.Failure ram x f h es s y k b wire pre e post bad v)
    (fail : Traffic.Walk status i (Abort.ops h s b wire) j false xs) :
    Abort.Loss ram x f h es s y k b status i j xs ∨
    (∃ m seen next left, Traffic.attempted h.nonce e bad = seen ++ next :: left ∧
      xs = Traffic.intake b ++ Traffic.exchange h.nonce pre ++ Traffic.send (e.bytes h.nonce) ++
        Traffic.receive seen ∧ Traffic.Walk status i xs m true xs ∧
      Traffic.Poll status m (.rx next) j false ∧ Abort.Cause status false m j) := by
  have w := a.trace
  simp only [Abort.ops, w.echo, w.refused.stopped, ← List.append_assoc] at fail
  rcases Abort.first fail with early | ⟨_, _, front, stopped, rfl⟩
  · left
    apply Abort.failed_turn p ok
    have full := early.cut (Traffic.receive (e.ack h.nonce) ++ Traffic.exchange h.nonce post ++
      Traffic.advance (play s b).after.count)
    simpa only [Traffic.turn, w.entries, Traffic.exchange, List.flatMap_append,
      List.flatMap_cons, List.append_assoc] using full
  · obtain ⟨m, op, tail, split, moved, poll⟩ := stopped.failed
    obtain ⟨seen, rem, bytes, prefixEq, suffix⟩ := List.map_eq_append_iff.mp split
    obtain ⟨next, left, rfl, rfl, rfl⟩ := List.map_eq_cons_iff.mp suffix
    exact .inr ⟨m, seen, next, left, bytes, congrArg (_ ++ ·) prefixEq.symm,
      front.append moved, poll, (Abort.cause rfl).mp poll⟩

#print axioms earlier
end FormLang.Architecture.ServiceResident.Raw
