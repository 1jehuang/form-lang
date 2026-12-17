import FormLang.Architecture.ServiceResidentNotifyTimeline

namespace FormLang.Architecture.ServiceResidentWitnessElf.Notify
open Backend.X64
open ServicePilotWirePoll (Status)
open Enroll (S Core machine point)
open Packet (Code)
open Done (attempted wrote Delivered price)
open Sys.KResident (putLE Entry)

theorem Aligned.atIndex {nonce st j ops es xs slots} {i : Nat} {e}
    (l : Aligned nonce st j ops es xs slots) (row : es[i]? = some e) :
    ∃ x a, xs[i]? = some x ∧ slots[i]? = some a ∧
      (Advance.remaining x e = 0 → ∃ k, Due nonce st j ops e a k) := by
  induction l generalizing i with
  | nil => simp at row
  | cons due _ ih =>
    cases i with
    | zero =>
      simp at row
      subst e
      exact ⟨_, _, rfl, rfl, due⟩
    | succ i => exact ih (i := i) row

theorem Due.range {nonce st j ops e a k} (q : Due nonce st j ops e a k) :
    a.afterACK+12 ≤ k ∧ k ≤ a.afterACK+12000000 ∧ k ≤ j := by
  obtain ⟨_, _, tail⟩ := q.rest
  obtain ⟨_, _, _, _, _, lo⟩ := ServiceResident.Abort.cost q.send
  obtain ⟨_, _, _, _, _, last⟩ := ServiceResident.Abort.cost tail
  obtain ⟨_, w, _, hi⟩ := Traffic.bounded_walk st a.afterACK
    (ops := Traffic.advance e.number) (Traffic.send_fixed _)
  have len : (Traffic.advance e.number).length = 12 := by
    simp [Traffic.advance, Traffic.send, putLE]
    decide +kernel
  rw [← (q.send.unique w).1, len] at hi
  rw [len] at lo
  exact ⟨by omega, hi, by omega⟩

#print axioms Aligned.atIndex
#print axioms Due.range

end FormLang.Architecture.ServiceResidentWitnessElf.Notify
