import FormLang.Architecture.ServiceResidentNotifyWait

namespace FormLang.Architecture.ServiceResidentWitnessElf.Notify
open Backend.X64
open ServicePilotWirePoll (Status)
open Enroll (S Core machine point)
open Packet (Code)
open Done (attempted wrote Delivered price)
open Sys.KResident (putLE Entry)
variable {c : Core} {st : Status} {i j cx count : Nat} {ok : Bool} {ops : List Traffic.Op}

def Field.pc (w : Field) (k : Nat) := if k = w.size then w.next else w.beginPC

private theorem head {w : Field} {xs ys : List UInt8} {v : UInt8}
    (h : w.bytes count = xs ++ v :: ys) :
    xs.length < w.size ∧ ((w.bytes count)[xs.length]?).getD 0 = v := by
  have len := w.length count
  rw [h,List.length_append,List.length_cons] at len
  refine ⟨by omega, ?_⟩
  rw [h,List.getElem?_append_right (Nat.le_refl _),Nat.sub_self]; rfl

private theorem loop (w : Field) (xs ys : List UInt8) (h : w.bytes count = xs ++ ys)
    (t : Ready c) (data : Content c.base.m.mem count) (pos : c.si = w.base+xs.length)
    (p : Traffic.Walk st i (Traffic.send ys) j ok ops) :
    i ≤ j ∧ (ok = false ∨ ys ≠ [] → i < j) ∧ ∃ b, Ready b ∧ Delivered c b ops ∧
      At st (price st i j ok ops.length - 1) c (w.pc xs.length) i cx b
        (if ok then w.next else 0x11e450) j cx := by
  induction ys generalizing c i xs ops with
  | nil =>
    cases p
    have e := w.length count
    rw [h,List.append_nil] at e
    refine ⟨Nat.le_refl _, by simp, c, t, ⟨rfl,rfl,rfl,(List.append_nil _).symm⟩, ?_⟩
    simp only [Field.pc,e,ite_true,price,Nat.sub_self,Nat.mul_zero,List.length_nil,Nat.add_zero,
      Nat.zero_add]
    exact fun ax dx z f => ⟨ax,dx,z,f,rfl⟩
  | cons v ys ih =>
    obtain ⟨lt,val⟩ := head h
    rw [Field.pc,ite_eq_right (Nat.ne_of_lt lt)]
    cases p with
    | stop fail =>
      obtain ⟨l,_,m,path⟩ := failed (cx := cx) w t fail
      refine ⟨Nat.le_of_lt l,fun _ => l,attempted c m,t.attempt m,⟨rfl,rfl,rfl,(List.append_nil _).symm⟩,?_⟩
      rw [List.length_nil,show price st i j false 0 - 1 = (if st (j-1) &&& 0x1e = 0 then 8*(j-i)+2
        else 8*(j-i)-1) by unfold price; simp only [Bool.false_eq_true, ↓reduceIte]; split <;> omega]
      exact path
    | @move _ k _ _ _ _ rest good tail =>
      obtain ⟨l,_,piece⟩ := sent (cx := cx) w t data pos lt val good
      let a := wrote (attempted c (k-i-1)) v
      have cons : w.bytes count = (xs ++ [v]) ++ ys := by rw [List.append_assoc]; exact h
      have atNext : a.si = w.base+(xs ++ [v]).length := by
        change c.si + 1 = _
        rw [pos,List.length_append,Nat.add_assoc]; rfl
      obtain ⟨le,more,b,ready,del,out⟩ := ih (c := a) _ cons ((t.attempt (k-i-1)).write v) data atNext tail
      refine ⟨by omega,fun _ => by omega,b,ready,del.cons,?_⟩
      rw [List.length_cons,Done.add_byte l le (fun h => more (.inl h))]
      rw [List.length_append] at out
      exact piece.join out

theorem Field.walk (w : Field) (t : Ready c) (data : Content c.base.m.mem count)
    (p : Traffic.Walk st i (Traffic.send (w.bytes count)) j ok ops) :
    i < j ∧ ∃ b, Ready b ∧ Delivered c b ops ∧ At st (price st i j ok ops.length) c w.start i cx b
      (if ok then w.next else 0x11e450) j cx := by
  obtain ⟨le,more,b,ready,del,path⟩ := loop (cx := cx) (c := init c w) w [] (w.bytes count) rfl ⟨t.code,t.bx,t.tx⟩ data rfl p
  have pos : 0 < w.size := by cases w <;> decide
  have lt := more (.inr (by
    intro e
    have len := w.length count
    rw [e,List.length_nil] at len
    omega))
  refine ⟨lt,b,ready,⟨del.base,del.sp,del.rx,del.sent⟩,?_⟩
  rw [Field.pc,List.length_nil,ite_eq_right (Nat.ne_of_lt pos)] at path
  have ge : 1 ≤ price st i j ok ops.length := by unfold price; omega
  simpa only [Nat.add_sub_of_le ge] using (pointer w t).join path

#print axioms Field.walk

end FormLang.Architecture.ServiceResidentWitnessElf.Notify
