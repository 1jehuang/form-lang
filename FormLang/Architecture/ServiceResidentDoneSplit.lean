import FormLang.Architecture.ServiceResidentTrafficPoll
import FormLang.Architecture.ServiceResidentEnrollFrame

namespace FormLang.Architecture.ServiceResidentWitnessElf.Done
open Backend.X64 Sys.KResident
open ServicePilotWirePoll (Status)
open Enroll (S Core machine point)

private theorem splitAt {st : Status} {i j ok ops} {a b : List Traffic.Op}
    (p : Traffic.Walk st i (a ++ b) j ok ops) :
    (Traffic.Walk st i a j false ops ∧ ok = false ∧ ops.length < a.length) ∨
    ∃ k ys, Traffic.Walk st i a k true a ∧ Traffic.Walk st k b j ok ys ∧ ops = a ++ ys := by
  induction a generalizing i ops with
  | nil => exact .inr ⟨i, ops, .done i, p, rfl⟩
  | cons op a ih =>
    rw [List.cons_append] at p
    cases p with
    | stop bad => exact .inl ⟨.stop bad, rfl, Nat.zero_lt_succ _⟩
    | move good tail =>
      rcases ih tail with ⟨bad, rfl, lt⟩ | ⟨k, ys, front, rest, rfl⟩
      · exact .inl ⟨.move good bad, rfl, Nat.succ_lt_succ lt⟩
      · exact .inr ⟨k, ys, .move good front, rest, rfl⟩

/-- In the fixed resident projection, a failure before the count retains
exactly the transmitted prefix of the four-byte magic. -/
theorem split {st i j ok ops count} (p : Traffic.Walk st i (Traffic.send (done count)) j ok ops) :
    (Traffic.Walk st i (Traffic.send "DONE".toUTF8.toList) j false ops ∧ ok = false ∧ ops.length < 4) ∨
    ∃ k ys, Traffic.Walk st i (Traffic.send "DONE".toUTF8.toList) k true (Traffic.send "DONE".toUTF8.toList) ∧
      Traffic.Walk st k (Traffic.send (putLE 8 count)) j ok ys ∧
      ops = Traffic.send "DONE".toUTF8.toList ++ ys := by
  rw [done, Traffic.send, List.map_append] at p
  have len : "DONE".toUTF8.toList.length = 4 := by decide +kernel
  simpa only [Traffic.send, List.length_map, len] using splitAt p

#print axioms split
end FormLang.Architecture.ServiceResidentWitnessElf.Done
