import FormLang.Architecture.ServiceResidentEnrollMaskByte
import FormLang.Architecture.ServiceResidentEnrollEpochByte
import FormLang.Architecture.ServiceResidentEnrollFuelByte
import FormLang.Architecture.ServiceResidentEnrollOutByte
import FormLang.Architecture.ServiceResidentEnrollInput
import FormLang.Architecture.ServiceResidentEnrollShape
import FormLang.Architecture.ServiceResidentEnrollPoll
import FormLang.Architecture.ServiceResidentAbortWork

namespace FormLang.Architecture.ServiceResidentWitnessElf.Enroll
open Backend.X64 Sys.KResident
open ServicePilotWirePoll (Status)

open ServiceResident.Raw
namespace Field

variable {q : Field} {c : Core} {n : Nat}

theorem transfer_run (t : Text c.base.m.mem) (st d : Status) (i : Nat) (span : q.Span c n)
    (pos : 0 < n) : Path st d q.length c q.transfer i (q.move c (q.data c d)) (q.after n) i := by
  cases q with
  | mask => exact mask_byte t st d i span pos
  | epoch => exact epoch_byte t st d i span pos
  | fuel => exact fuel_byte t st d i span pos
  | ready => exact tx_byte t .ready rfl st d i span pos
  | echo => exact tx_byte t .echo rfl st d i span pos

private def op (q : Field) (b : UInt8) := if q.tx then Traffic.Op.tx b else Traffic.Op.rx b

private theorem head (b : UInt8) (bs : Bytes) : q.ops (b::bs) = q.op b :: q.ops bs := by
  unfold ops op
  split <;> rfl

private theorem dir (q : Field) (b : UInt8) :
    (q.op b).waits = false ∧ (q.op b).transmit = q.tx := by
  cases q <;> exact ⟨rfl,rfl⟩

/-- TX bytes come from live image data, RX bytes from the next unconsumed input. -/
def Source (q : Field) (c : Core) (bs : Bytes) := q.tx = true →
  ServiceLoader.block (Prime.image c.base.m.mem) (q.addr c) bs.length = bs

private theorem consume {b : UInt8} {bs : Bytes} {d : Status} {ys : List Traffic.Op}
    (src : Follows d c.rx (q.op b :: ys)) (tx : q.Source c (b::bs)) :
    q.data c d = b ∧ Follows d (q.move c b).rx ys ∧ q.Source (q.move c b) bs := by
  cases h : q.tx with
  | false =>
    simp only [op, h, Bool.false_eq_true, ite_false] at src
    have eq : (q.move c b).rx = c.rx+1 := by cases q <;> first | rfl | contradiction
    simp only [eq, data, h, Bool.false_eq_true, ite_false]
    exact ⟨(first_byte src).1, (first_byte src).2, fun h' => by rw [h] at h'; contradiction⟩
  | true =>
    have eq : (q.move c b).rx = c.rx := by cases q <;> first | rfl | contradiction
    obtain ⟨a,e⟩ := source (bs := bs) h (tx h) d
    rw [eq]
    rw [op, ite_eq_left h] at src
    exact ⟨a, by simpa [Follows, Traffic.stream, Traffic.Op.transmit] using src, fun _ => e⟩

private theorem price {st : Status} {i j k ok b ys bs}
    (p : Traffic.Poll st i (q.op b) k true) (w : Traffic.Walk st k bs j ok ys) :
    q.meter st i j ok (ys.length+1) = 8*(k-i) + q.length + q.meter st k j ok ys.length := by
  have before := (ServiceResident.Abort.bounds (dir q b).1 p).1
  obtain ⟨_,_,_,_,_,later⟩ := ServiceResident.Abort.cost w
  unfold meter
  rw [Nat.mul_succ]
  cases ok <;> simp only [refused, Bool.false_eq_true, ite_false, ite_true] at later ⊢ <;> omega

/-- The same decoder and status tape account for each completed byte and the
first error, including the last permitted sample of a finite wait. -/
theorem walk {st d : Status} {i j ok ys} (q : Field) (t : Text c.base.m.mem) (bs : Bytes)
    (ne : bs ≠ []) (span : q.Span c bs.length) (p : Traffic.Walk st i (q.ops bs) j ok ys)
    (src : Follows d c.rx ys) (tx : q.Source c bs)
    (saved : ok = false → c.sp = 0x11af90) :
    Path st d (q.meter st i j ok ys.length) c q.beginAt i
      (q.endAt (q.copies c (bs.take ys.length)) ok) (q.target ok) j := by
  induction bs generalizing c i ys with
  | nil => contradiction
  | cons b bs ih =>
    rw [head] at p
    have ⟨fixed,way⟩ := dir q b
    cases p with
    | stop fail =>
      simpa only [meter, Bool.false_eq_true, ite_false, List.length_nil, Nat.mul_zero, Nat.add_zero,
        List.take_zero, copies, endAt, target] using Enroll.refused t q d fixed way fail (saved rfl)
    | @move _ k _ _ _ _ zs hit rest =>
      have r := poll t q d fixed way hit
      have ⟨eq,follow,more⟩ := consume src tx
      have a := transfer_run t st d k span (List.length_pos_iff.mpr (by simp))
      rw [eq] at a
      have one := r.then a
      rw [List.length_cons,price hit rest,List.take_succ_cons,copies]
      cases bs with
      | nil =>
        have done : q.ops [] = [] := by unfold ops; split <;> rfl
        rw [done] at rest
        cases rest
        simpa only [meter, ite_true, Nat.sub_self, List.length_nil, Nat.mul_zero, Nat.add_zero,
          List.take_zero, copies, endAt, target, List.length_cons, after] using one
      | cons x xs =>
        have ⟨post,tail⟩ := remains t span b
        have back : q.after (b::x::xs).length = q.beginAt := by simp [after]
        rw [back] at one
        exact one.then (ih post (by simp) tail rest follow more (by
          intro e; cases q <;> exact saved e))

end Field

#print axioms Field.walk

#print axioms Field.transfer_run

end FormLang.Architecture.ServiceResidentWitnessElf.Enroll