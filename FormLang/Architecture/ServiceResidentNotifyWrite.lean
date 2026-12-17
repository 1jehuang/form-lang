import FormLang.Architecture.ServiceResidentNotifyField
import FormLang.Architecture.ServiceResidentNotifySplit
import FormLang.Architecture.ServiceResidentNotifyBill

namespace FormLang.Architecture.ServiceResidentWitnessElf.Notify
open Backend.X64
open ServicePilotWirePoll (Status)
open Enroll (S Core machine point)
open Packet (Code)
open Done (attempted wrote Delivered price)
open Sys.KResident (putLE Entry)
variable {st : Status} {i j k n cx : Nat} {ok : Bool} {ops : List Traffic.Op} {c : Core}

private theorem two (a : i < k) (l : k < j) :
    bill st i j ok (4+n) = price st i k true 4 + price st k j ok n + (if ok then 3 else 0) := by
  have len : 4 ≤ 4+n := by omega
  cases ok <;> simp only [bill,price,len,Bool.false_eq_true,↓reduceIte] <;> omega

/-- Both pointers and the three-instruction handoff are paid only when
reached. On failure ECX is still the value at the drained selector. -/
theorem write (t : Ready c) (data : Content c.base.m.mem n)
    (walk : Traffic.Walk st i (Traffic.send (payload n)) j ok ops) :
    ∃ b, Ready b ∧ Delivered c b ops ∧ (ok = true → b.bp = (c.sp+0x3e)%2^64) ∧
      At st (bill st i j ok ops.length) c 0x11eb26 i cx b
        (if ok then 0x11e428 else 0x11e450) j (if ok then 1 else cx) := by
  rcases split walk with ⟨q,rfl,lt⟩ | ⟨k,ys,q,r,rfl⟩
  · obtain ⟨_,b,h,g,e⟩ := Field.walk .banner (cx := cx) t data q
    refine ⟨b,h,g,by simp,?_⟩
    have same : bill st i j false ops.length = price st i j false ops.length := by
      rw [bill,ite_eq_right (Nat.not_le_of_lt lt),Nat.add_zero]; rfl
    rw [same]
    exact e
  · obtain ⟨a,b,ready₁,g,e⟩ := Field.walk .banner (cx := cx) t data q
    have src : Content b.base.m.mem n := g.base ▸ data
    obtain ⟨l,m,h,f,u⟩ := Field.walk .count (cx := cx) ready₁ src r
    have four : (Traffic.send "NEXT".toUTF8.toList).length = 4 := by decide +kernel
    rw [four] at e
    rw [List.length_append,four,two a l]
    have del := g.append f
    cases ok with
    | false => exact ⟨m,h,del,by simp,e.join u⟩
    | true =>
      refine ⟨{m with bp := (m.sp+0x3e)%2^64},⟨h.code,h.bx,h.tx⟩,
        ⟨del.base,del.sp,del.rx,del.sent⟩,?_,(e.join u).join (success h)⟩
      intro _
      exact congrArg (fun p => (p+0x3e)%2^64) del.sp

#print axioms write

end FormLang.Architecture.ServiceResidentWitnessElf.Notify
