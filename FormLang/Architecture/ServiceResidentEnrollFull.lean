import FormLang.Architecture.ServiceResidentEnrollFlow
import FormLang.Architecture.ServiceResidentEnrollCopies

namespace FormLang.Architecture.ServiceResidentWitnessElf.Enroll
open Backend.X64 Sys.KResident
open ServicePilotWirePoll (Status)

variable {c : Core} {st d : Status} {i j ys} {bs : Bytes} {q : Field}

theorem Field.complete (w : Traffic.Walk st i (q.ops bs) j true ys) : ys = q.ops bs := by
  generalize q.ops bs = ops at w ⊢
  induction ops generalizing i ys with
  | nil => cases w; rfl
  | cons op ops ih =>
    cases w with
    | move _ tail => rw [ih tail]

/-- Exact successful field flow in the fixed 64-bit resident projection. -/
theorem Field.passed (t : Text c.base.m.mem) (ne : bs ≠ []) (span : q.Span c bs.length)
    (w : Traffic.Walk st i (q.ops bs) j true ys) (src : ServiceResident.Raw.Follows d c.rx ys)
    (tx : q.Source c bs) :
    Flow st d c q.beginAt i (q.copies c bs) q.done j ys (q.length * bs.length) := by
  have path := q.walk t bs ne span w src tx (by simp)
  have len : ys.length = bs.length := by
    rw [q.complete w, ops]
    split <;> simp [Traffic.send, Traffic.receive]
  rw [len, List.take_length] at path
  have le : i ≤ j := by
    obtain ⟨_, _, _, eq, _⟩ := ServiceResident.Abort.cost w
    omega
  rw [q.complete w]
  refine ⟨path, le, ?_, ?_⟩ <;> cases q <;>
    simp [ops, Field.tx, mask_copies, epoch_copies _ _ ne, fuel_copies,
      tx_copies .ready rfl, tx_copies .echo rfl, Traffic.send_stream, Traffic.receive_stream]

#print axioms Field.complete
#print axioms Field.passed

end FormLang.Architecture.ServiceResidentWitnessElf.Enroll