import FormLang.Architecture.ServiceResidentTransmitSegment

namespace FormLang.Architecture.ServiceResidentWitnessElf.Transmit
open Backend.X64
open Dispatch.Low (touch)
open Packet (Code)
open Scrub.Low (byte)
open Sys.KResident (Entry)
open ServicePilotWirePoll (Status)
variable {v : XSt} {c : Core} {st : Status} {i j k : Nat} {ok : Bool}
  {ops : List Traffic.Op} {w : Field}

/-- Induction on the unconsumed suffix. Carry the real pointer, live registers,
cache updates and exact output rather than installing a source array. -/
private theorem suffix {xs : List UInt8} (r : Cursor w v c k)
    (drop : (w.bytes v).drop k = xs) (size : k+xs.length = w.size)
    (p : Traffic.Walk st i (Traffic.send xs) j ok ops) :
    ∃ b, At st (pulse st i j ok + w.extra * ops.length) c
      (if k = w.size then w.next else w.beginPC) i b (if ok then w.next else 0x11e77c) j ∧
      Delivered v c b ops ok w.next := by
  induction xs generalizing c i k ops with
  | nil =>
    cases p
    simp only [List.length_nil,Nat.add_zero] at size
    rw [ite_eq_left size]
    simp only [pulse,↓reduceIte,Nat.sub_self,List.length_nil,Nat.mul_zero,Nat.zero_add]
    exact ⟨c,At.idle _ _ _ _,r.toReady,(List.append_nil _).symm,fun _ => r.after⟩
  | cons a xs ih =>
    rw [List.length_cons] at size
    have lt : k < w.size := by omega
    rw [ite_eq_right (Nat.ne_of_lt lt)]
    obtain ⟨val,tail⟩ := after_head drop
    subst a
    cases p with
    | stop h =>
      obtain ⟨_,_,n,path⟩ := wait w r.text r.ports h
      simp only [List.length_nil,Nat.mul_zero,Nat.add_zero]
      exact ⟨_,path,(r.wait n).toReady,by rw [attempted_sent]; simp,nofun⟩
    | move h rest =>
      obtain ⟨inc,_,n,path⟩ := wait w r.text r.ports h
      have cursor := r.wait n
      have one := path.join (emit cursor lt)
      obtain ⟨b,more,d⟩ := ih (cursor.next (symbol w v k)) tail (by omega) rest
      rw [List.length_cons,extra_add w inc rest]
      exact ⟨b,one.join more,d.cons⟩

/-- A whole field, including its pointer setup even on a first-byte failure. -/
theorem field (w : Field) (r : Ready v c) (a : Args v c w.start)
    (p : Traffic.Walk st i (Traffic.send (w.bytes v)) j ok ops) :
    ∃ b, At st (w.setup+(pulse st i j ok + w.extra * ops.length)) c w.start i b
      (if ok then w.next else 0x11e77c) j ∧ Delivered v c b ops ok w.next := by
  obtain ⟨b,trace,d⟩ := suffix (begin_field w r a) (List.drop_zero) (by rw [Nat.zero_add,Field.length]) p
  have ne : 0 ≠ w.size := by cases w <;> decide
  rw [ite_eq_right ne] at trace
  exact ⟨b,(setup w r a).join trace,d.ready,by rw [d.sent,init_sent],d.next⟩

#print axioms field

end FormLang.Architecture.ServiceResidentWitnessElf.Transmit
