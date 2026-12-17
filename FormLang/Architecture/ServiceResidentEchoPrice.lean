import FormLang.Architecture.ServiceResidentEchoRows

namespace FormLang.Architecture.ServiceResidentWitnessElf.Echo
open Backend.X64
open Dispatch.Low (touch)
open Packet (Code)
open Scrub.Low (byte)
open Sys.KResident (Entry)
open ServicePilotWirePoll (Status)
open Transmit (Slot)

/-- Actual send and ACK bills over disjoint status intervals in the fixed
64-bit resident projection. -/
theorem Rows.price {ram f nonce st d j ops es xs slots ns i}
    (r : Rows ram f nonce st d j ops es xs slots ns)
    (w : Transmit.Timed nonce st j ops i es slots) :
    ns.length = es.length ∧ 773*es.length ≤ (slots.map Slot.cost).sum + ns.sum ∧
    (slots.map Slot.cost).sum + ns.sum ≤ 416000384*es.length ∧
    (slots.map Slot.cost).sum + ns.sum ≤ 8*(j-i)+384*es.length := by
  induction r generalizing i with
  | nil => simp
  | @cons x e a v bank fs t n z es xs slots ns receipt _ ih =>
    cases w with
    | cons start valid tail =>
      have suffix := ih tail
      obtain ⟨_, full, lo, hi⟩ := Transmit.sent valid.tx
      have size := (full.mp rfl).trans (e.length nonce).2
      simp only [ite_true, Nat.add_zero, size] at lo hi
      obtain ⟨_, reads, _, ⟨late, bound, _, bill⟩, low, high, _⟩ := receipt.ack.plan.time
      obtain ⟨rest, _, post⟩ := valid.post
      obtain ⟨_, _, _, finish, _⟩ := ServiceResident.Abort.cost post
      simp only [List.length_cons, List.map_cons, List.sum_cons, Slot.cost]
      refine ⟨congrArg Nat.succ suffix.1, ?_, ?_, ?_⟩
      all_goals omega

#print axioms Rows.price
end FormLang.Architecture.ServiceResidentWitnessElf.Echo
