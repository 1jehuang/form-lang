import FormLang.Architecture.ServiceResidentSubmitCursor

namespace FormLang.Architecture.ServiceResidentWitnessElf.Submit
open Backend.X64
open ServicePilotWirePoll (Status)
open Sys.KResident hiding store
open Enroll (S Core machine point)
open ServiceResidentPacked (store write base place)

open Traffic (Walk receive)
open ServiceResident.Raw (Follows)
variable {st d : Status} {m pos i j : Nat} {c u : Core} {x : XSt} {b : Batch}
  {ps : List (Nat × Bytes)}

/-- One selected slot. The byte read at the occupancy test is derived
from the already delivered prefix and the original empty rows. -/
theorem Cursor.take {h : Header} {bs : Bytes}
    (a : Cursor x b pos c ((pos,bs)::ps)) (ok : b.Valid h h.start) (nil : Intake.Pending x [])
    (lt : pos < 16) (bit : Enroll.testBit b.mask pos = true)
    (w : Walk st i (receive (putPacket bs)) j true (receive (putPacket bs)))
    (src : Follows d c.rx (receive (putPacket bs))) :
    ∃ u, At st d (7+(34+(if bs.length=0 then 0 else 2)+15*bs.length)+
        8*(j-i-(putPacket bs).length)) c (siteAt pos) i 0 u (siteAt (pos+1)) j 0 ∧
      Cursor x b (pos+1) u ps ∧ u.rx = c.rx+(putPacket bs).length ∧ u.sp = c.sp := by
  have test := a.branch (st := st) (d := d) (i := i) lt
  rw [bit] at test
  obtain ⟨fs,split,eq⟩ := a.done
  have empty := free ok nil split lt
  rw [← eq] at empty
  have sz : bs.length ≤ 268 := a.sizes (pos,bs) (by simp)
  obtain ⟨r,s,e,path⟩ := record (cx := 0) a.text a.bx a.data a.ptr a.flag lt empty sz w src
  let v := {c with
    base := (place c.base pos bs).setM (0x600400+32*pos) 1,
    rx := c.rx+(putPacket bs).length, si := r, r8 := s, r11 := e}
  have slot : Slot b.mask pos v := ⟨path.text a.text,a.bx,a.data,a.mask,a.index,a.ptr,a.flag⟩
  obtain ⟨move,cursor⟩ := slot.next (st := st) (d := d) (i := j) lt
  have p := (test.join path).join move
  have ids := a.ids
  rw [List.map_cons, Enroll.choose ok.maskFits lt, bit, ite_eq_left rfl] at ids
  refine ⟨bump v,?_, ⟨cursor,(List.cons.inj ids).2,fun y hy => a.sizes y (List.mem_cons_of_mem _ hy),
    fs ++ [⟨pos,bs⟩],?_,?_⟩,rfl,rfl⟩
  · rw [show 7+(34+(if bs.length=0 then 0 else 2)+15*bs.length)+8*(j-i-(putPacket bs).length) =
      2+(34+(if bs.length=0 then 0 else 2)+15*bs.length+8*(j-i-(putPacket bs).length))+5 by omega]
    exact p
  · rw [split,List.append_assoc]; rfl
  · change (place c.base pos bs).setM _ 1 = _
    rw [eq,publish_mark lt sz bit]

#print axioms Cursor.take

end FormLang.Architecture.ServiceResidentWitnessElf.Submit
