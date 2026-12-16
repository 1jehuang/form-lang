import FormLang.Architecture.ServiceResidentEnrollFlow
import FormLang.Architecture.ServiceResidentEnrollCopies

namespace FormLang.Architecture.ServiceResidentWitnessElf.Enroll
open Backend.X64 Sys.KResident
open ServicePilotWirePoll (Status)
open Traffic

variable {q : Field} {bs : Bytes} {s : Status} {i j ys}

private theorem taken (w : Walk s i (q.ops bs) j false ys) (c : Core) :
    let v := q.copies c (bs.take ys.length)
    ys.length < bs.length ∧ v.rx = c.rx + (stream false ys).length ∧
      v.sent = c.sent ++ stream true ys := by
  induction bs generalizing i ys c with
  | nil =>
    rw [show q.ops [] = [] by unfold Field.ops; split <;> rfl] at w
    cases w
  | cons b bs ih =>
    rw [show q.ops (b::bs) = (if q.tx then Op.tx b else Op.rx b) :: q.ops bs by
      unfold Field.ops; split <;> rfl] at w
    cases w with
    | stop => simp [Field.copies, stream]
    | move _ rest =>
      obtain ⟨lt,rx,out⟩ := ih rest (q.move c b)
      simp only [List.length_cons, List.take_succ_cons, Field.copies, rx, out]
      refine ⟨Nat.succ_lt_succ lt, ?_⟩
      cases q <;> simp [Field.move, Field.tx, stream, Op.transmit, Op.byte,
        Nat.add_assoc, Nat.one_add]

/-- In the fixed resident projection the first untransferred byte pays for unwind. -/
theorem Field.short (w : Traffic.Walk s i (q.ops bs) j false ys) (c : Core) :
    let v := q.endAt (q.copies c (bs.take ys.length)) false
    i ≤ j ∧ ys.length < bs.length ∧
      q.meter s i j false ys.length ≤ 8*(j-i)+q.length*bs.length ∧
      v.rx = c.rx + (Traffic.stream false ys).length ∧ v.sent = c.sent ++ Traffic.stream true ys := by
  obtain ⟨lt,rx,out⟩ := taken w c
  obtain ⟨_,_,_,_,_,low⟩ := ServiceResident.Abort.cost w
  simp only [Bool.false_eq_true, ite_false] at low
  refine ⟨by omega, lt, ?_, ?_⟩
  · have pay := Nat.mul_le_mul_left q.length (Nat.succ_le_of_lt lt)
    rw [Nat.mul_succ] at pay
    have min : 6 ≤ q.length := by cases q <;> decide
    have cap (e : Bool) : q.overhead e ≤ 6 := by cases q <;> cases e <;> decide
    simp only [meter, Bool.false_eq_true, ite_false, refused]
    have := cap (s (j-1) &&& 0x1e != 0)
    omega
  · cases q <;> exact ⟨rx,out⟩

#print axioms Field.short

end FormLang.Architecture.ServiceResidentWitnessElf.Enroll
