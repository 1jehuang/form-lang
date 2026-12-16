import FormLang.Architecture.ServiceResidentDeclineHalt
import FormLang.Architecture.ServiceResidentDeclinePrefix
import FormLang.Architecture.ServiceResidentDeclineBytes
import FormLang.Architecture.ServiceResidentDeclineReset
import FormLang.Architecture.ServiceResidentDeclineAll
import FormLang.Architecture.ServiceResidentSubmitWindow

namespace FormLang.Architecture.ServiceResidentWitnessElf.Submit
open Backend.X64
open ServicePilotWirePoll (Status)
open Sys.KResident hiding store
open Enroll (S Core machine point)
open ServiceResidentPacked (store write base place)

open Traffic (Walk Poll receive)
open ServiceResident.Raw (Follows Oversize)
/-- A real branch to the shared refusal return. Only the completely received
rows are published. The incomplete row keeps its old tag and its unread tail. -/
structure Rejected (ram : BootByteWalk.Bytes) (x : XSt) (h : Header) (st d : Status)
    (s : S) (k : Nat) (u v : S) : Prop where
  path : Window st d k s u
  pc : u.pc = 0x11e450
  stack : u.sp = 0x11af90
  cx : u.cx = 0
  partialRow : ∃ ps lane xs, Fault h s.bp st d s.reads s.rx u.reads ps lane xs ∧
    lane < 16 ∧ xs.length ≤ 269 ∧ u.base = incomplete s.base s.bp ps lane xs ∧
    u.rx = s.rx+(packets ps ++ xs).length ∧ Scrub.Low.byte u.base (base lane) = 0
  quiet : u.sent = s.sent
  ticks : k ≤ 34560070000
  ret : Mask.Trail st d 9 u v
  back : Mask.Returned x v
  mem : v.base.m.mem = u.base.m.mem
  ports : v.reads = u.reads ∧ v.rx = u.rx ∧ v.sent = u.sent
  endAt : ∀ irq, Done.End x st d irq u 9 v false

theorem Fault.aborted {ram x h st d j ps lane xs} {s : S}
    (bad : Fault h s.bp st d s.reads s.rx j ps lane xs) (a : Enroll.Prepared ram x h s)
    (text : Text s.base.m.mem) (mask : Mask.Text s.base.m.mem) (pc : s.pc = 0x11e4c0)
    (cx : s.cx = 0) (bx : s.bx = 0x3fd) (data : s.r12 = 0x3f8) :
    ∃ k u v, Rejected ram x h st d s k u v ∧ u.reads = j ∧
      u.base = incomplete s.base s.bp ps lane xs := by
  obtain ⟨c,i,front,slot,lt,empty,img,rx,sp,le,halt,src⟩ := bad.seek text (pending a) bx data rfl
  obtain ⟨w,n,price,move,wb,wr,wsp⟩ := halt.branch slot lt empty src
  obtain ⟨ax,dx,z,f,path⟩ := (front.join move) s.ax s.dx s.zf s.cf
  let u := point w 0x11e450 j ax 0 dx z f
  have first : point s.toCore 0x11e4c0 s.reads s.ax 0 s.dx s.zf s.cf = s := by
    rw [← pc,← cx]; rfl
  rw [first] at path
  have stack : u.sp = 0x11af90 := wsp.trans (sp.trans a.ready.sp)
  obtain ⟨v,tr,out,mem,reads,got,sent,map⟩ := return_failed a mask path rfl stack rfl
  have im : u.base = incomplete s.base s.bp ps lane xs := wb.trans (by rw [img]; rfl)
  obtain ⟨later,sz,_⟩ := halt.bound
  have tag : Scrub.Low.byte u.base (base lane) = 0 := by
    rw [im, (untouched lt sz).2 lane lt |>.1, ← img, empty]
  have cursor : u.rx = s.rx+(packets ps ++ xs).length := by
    change w.rx = _
    rw [wr, rx, List.length_append, Nat.add_assoc]
  refine ⟨_,u,v,⟨window path (.inl rfl),rfl,stack,rfl,⟨ps,lane,xs,bad,lt,sz,im,cursor,tag⟩,
    (run_effect path.run).2.2.1,?_,tr,out,mem,⟨reads,got,sent⟩,failed_end tr out map⟩,rfl,im⟩
  obtain ⟨_,polls,_,work⟩ := bad.bound
  omega

#print axioms Fault.aborted

end FormLang.Architecture.ServiceResidentWitnessElf.Submit
