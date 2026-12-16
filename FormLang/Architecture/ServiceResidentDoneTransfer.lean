import FormLang.Architecture.ServiceResidentDoneField
import FormLang.Architecture.ServiceResidentDoneSplit
import FormLang.Architecture.ServiceResidentDoneSum

namespace FormLang.Architecture.ServiceResidentWitnessElf.Done
open Backend.X64 Sys.KResident
open ServicePilotWirePoll (Status)
open Enroll (S Core machine point)

variable {c : Core} {st : Status} {i j count : Nat} {ok : Bool} {ops : List Traffic.Op}

private theorem code (t : Text c.base.m.mem) (ok : Bool) :
    At st (if ok then 2 else 0) c (if ok then 0x11ec0f else 0x11e450) i 0 c
      0x11e450 i (if ok then 1 else 0) := by
  cases ok
  · exact fun ax dx z f => ⟨ax,dx,z,f,rfl⟩
  · exact success t

/-- The status walk determines the exact bytes written before RET.
The count loop is entered only after all four magic bytes leave. -/
theorem transfer (t : Text c.base.m.mem) (data : Content c.base.m.mem count)
    (p : Traffic.Walk st i (Traffic.send (done count)) j ok ops) :
    ∃ b, Delivered c b ops ∧ At st (bill st i j ok ops.length-9) c 0x11e989 i 0 b
      0x11e450 j (if ok then 1 else 0) := by
  rcases split p with ⟨q,rfl,lt⟩ | ⟨k,ys,q,r,rfl⟩
  · obtain ⟨_,b,h,e⟩ := Field.walk .banner (cx := 0) t data q
    rw [early lt, Nat.add_sub_cancel]
    exact ⟨b,h,e⟩
  · obtain ⟨a,b,g,e⟩ := Field.walk .banner (cx := 0) t data q
    have tx : Text b.base.m.mem := g.base ▸ t
    have src : Content b.base.m.mem count := g.base ▸ data
    obtain ⟨l,m,h,u⟩ := Field.walk .count (cx := 0) tx src r
    have text : Text m.base.m.mem := h.base ▸ tx
    have four : (Traffic.send "DONE".toUTF8.toList).length = 4 := by decide +kernel
    rw [four] at e
    rw [List.length_append, four,
      both (Nat.le_of_lt a) (Nat.le_of_lt l), Nat.add_sub_cancel]
    exact ⟨m,g.append h,(e.join u).join (code text ok)⟩

#print axioms transfer

end FormLang.Architecture.ServiceResidentWitnessElf.Done
