import FormLang.Architecture.ServiceResidentHelloLoop
import FormLang.Architecture.ServiceResidentHelloBill
import FormLang.Architecture.ServiceResidentHelloText
import FormLang.Architecture.ServiceResidentAbortWork

/-! Refine the existing chronological Walk. The completed samples include
an error or the millionth quiet poll even though its byte is not sent. -/
namespace FormLang.Architecture.ServiceResidentWitnessElf.Hello
open ServicePilotWirePoll (Status)

structure Ends (j : Nat) (ok : Bool) (s : S) : Prop where
  count : s.reads = j
  accepted : ok = true → s.pc = 0x11e21d ∧ s.sp = 0x11b018 ∧ s.di = 0x1007c7 ∧
    s.ax = 10 ∧ s.sent = bytes
  rejected : ok = false → s.pc = 0x1003da ∧ s.sp = 0x11b020 ∧ s.ax = 0

theorem Ends.stop {j ok s} (h : Ends j ok s) : stopped s.pc := by
  cases ok
  · exact .inr (h.rejected rfl).1
  · exact .inl (h.accepted rfl).1

variable {m : Prime.Mem} {st : Status} {i j : Nat} {ok : Bool} {xs : List Traffic.Op}

private theorem plus (st : Status) (ok : Bool) (n : Nat) {i k j : Nat} (ik : i ≤ k) (kj : k ≤ j) :
    bill st j ok (n+1) - 8*i = 8*(k-i)+6 + (bill st j ok n - 8*k) := by
  unfold bill
  omega

private theorem tail_run (t : Text m) (a c : List UInt8) (ax cx dx : Nat) (z : Bool)
    (eq : bytes = a ++ c) (ne : c ≠ []) (p : Traffic.Walk st i (Traffic.send c) j ok xs) :
    ∃ s, run m st (bill st j ok xs.length - 8*i) (beginAt a i ax cx dx z) = some s ∧
      s.sent = a ++ Traffic.stream true xs ∧ Ends j ok s := by
  induction c generalizing a i ax cx dx z xs with
  | nil => contradiction
  | cons b c ih =>
    change Traffic.Walk st i (.tx b :: Traffic.send c) j ok xs at p
    cases p with
    | stop poll =>
      obtain ⟨k,ret⟩ := refused t a b ax cx dx z poll
      have lt := (ServiceResident.Abort.bounds rfl poll).1
      have price : bill st j false 0 - 8*i = 8*(j-i) + if st (j-1) &&& 0x1e = 0 then 4 else 0 := by
        simp only [bill, Bool.false_eq_true, ↓reduceIte]
        omega
      rw [List.length_nil, price]
      exact ⟨_,ret,(List.append_nil a).symm,⟨rfl,by simp,fun _ => ⟨rfl,rfl,rfl⟩⟩⟩
    | @move _ k _ _ _ _ ys poll tail =>
      obtain ⟨f,one⟩ := sent t a b c eq ax cx dx z poll
      have lt := (ServiceResident.Abort.bounds rfl poll).1
      have rest : k ≤ j := by
        obtain ⟨_,_,_,e,_⟩ := ServiceResident.Abort.cost tail
        omega
      rw [List.length_cons, plus st ok _ (Nat.le_of_lt lt) rest]
      by_cases last : c = []
      · subst c
        change Traffic.Walk st k [] j ok ys at tail
        cases tail
        obtain ⟨pc,di,al,out⟩ := ready_at (i := j) (k := f) eq t
        have free : bill st j true 0 - 8*j = 0 := by simp [bill]
        rw [List.length_nil, free, Nat.add_zero]
        exact ⟨_,one,rfl,⟨rfl,fun _ => ⟨pc,rfl,di,al,out⟩,by simp⟩⟩
      · have part : bytes = (a ++ [b]) ++ c := by rw [List.append_assoc]; exact eq
        obtain ⟨v,following,output,endAt⟩ := ih (a ++ [b]) b.toNat f 0x3f8 false part last tail
        have back : c.isEmpty = false := List.isEmpty_eq_false_iff.mpr last
        rw [back] at one
        refine ⟨_,join one following,?_,endAt⟩
        rw [output, List.append_assoc]
        rfl

theorem execute {x u} (p : Prime.Setup x u) (w : Traffic.Walk st 0 (Traffic.send bytes) j ok xs) :
    ∃ s, run u.mem st (bill st j ok xs.length) (start u) = some s ∧
      s.sent = Traffic.stream true xs ∧ Ends j ok s := by
  obtain ⟨text,initial⟩ := attached p
  rw [initial]
  have nonempty : bytes ≠ [] := by intro h; have l := length; rw [h] at l; contradiction
  simpa only [Nat.mul_zero,Nat.sub_zero,List.nil_append] using
    tail_run text [] bytes u.ax u.cx u.dx u.zf rfl nonempty w

#print axioms Ends.stop
#print axioms execute
end FormLang.Architecture.ServiceResidentWitnessElf.Hello
