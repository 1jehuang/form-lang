import FormLang.Architecture.ServiceResidentSubmitScan
import FormLang.Architecture.ServiceResidentSubmitLive
import FormLang.Architecture.ServiceResidentSubmitWindow
import FormLang.Architecture.ServiceResidentSubmitProbe
import FormLang.Architecture.ServiceResidentSubmitProtected

namespace FormLang.Architecture.ServiceResidentWitnessElf.Submit
open Backend.X64
open ServicePilotWirePoll (Status)
open Sys.KResident hiding store
open Enroll (S Core machine point)
open ServiceResidentPacked (store write base place)

open Traffic (receive Walk Poll)
open ServiceResident.Raw (Follows)
variable {st d : Status} {c : Core} {i j k cx : Nat} {bs : Bytes}

/-- Instruction charge between the accepted mask branch and the probe
entry. Includes the three initial moves and the four dispatch instructions. -/
def price (b : Batch) (i j : Nat) : Nat :=
  119 + work b.packets + 8*(j-i-(packets b.packets).length)

/-- Explicit cuts before argument setup and after the translated CALL's
projected push. The former is the input to the existing scheduler relation. -/
structure Loaded (ram : BootByteWalk.Bytes) (x : XSt) (h : Header) (b : Batch)
    (st d : Status) (s : S) (j : Nat) (y v : S) : Prop where
  path : Window st d (price b s.reads j) s v
  front : Trail st d (price b s.reads j-3) s y
  back : Trail st d 3 y v
  link : ∃ c ax dx z f, c.sp = 0x11af90 ∧
    y = point (saved c) 0x11e541 j ax 0 dx z f ∧ v = point (pushed c) 0x11ec40 j ax 0 dx z f
  entry : y.pc = 0x11e541 ∧ v.pc = 0x11ec40 ∧ v.sp = 0x11af88 ∧
    v.base.m.mem 0x11af88 = 0x11e550 ∧ v.si = 64 ∧ v.di = 16 ∧ v.base.r 14 = 0
  reads : v.reads = j ∧ v.rx = s.rx+(packets b.packets).length ∧ v.sent = s.sent
  samples : s.reads+(packets b.packets).length ≤ j ∧ j-s.reads ≤ 1000000*(packets b.packets).length
  bound : price b s.reads j ≤ 34560065015
  image : y.base.m.mem = (Controller.intake (machine s) b).m.mem
  rows : Controller.Live ram h.nonce h.start.count (bank h.start.accounts)
      ((play h.start b).entries.map Entry.frame) (machine y)
  active : Scheduler.Active (machine y) (Sys.Kernel.rec h.start.cursor) b.mask
  zero : ServicePilotRecurring.counter (machine y) = 0
  savedFrame : Prologue.Saved x (machine y)
  clean : Controller.CleanStage (machine y)
  text : ServiceResidentWipe.Scrub.Text (ServicePilotLiveDecode.bytes (machine y))

/-- Derive the 16-slot scan from the installed table, not a fresh intake. -/
theorem load {ram x h s} {b : Batch} (a : Enroll.Prepared ram x h s) (ok : b.Valid h h.start)
    (t : Text s.base.m.mem) (pc : s.pc = 0x11e4c0) (cx : s.cx = 0)
    (bx : s.bx = 0x3fd) (data : s.r12 = 0x3f8) (bp : s.bp = b.mask) (r : s.base.r 13 = b.mask)
    (w : Walk st s.reads (receive (packets b.packets)) j true (receive (packets b.packets)))
    (src : Follows d s.rx (receive (packets b.packets))) :
    ∃ y v, Loaded ram x h b st d s j y v := by
  let start := {s.toCore with di := 0x11c103, r10 := 0x600400, r9 := 0}
  have p := init (c := s.toCore) (i := s.reads) (cx := 0) (st := st) (d := d) t
  have cur : Cursor s.base b 0 start b.packets := ⟨⟨t,bx,data,bp,rfl,rfl,rfl⟩,
    by rw [Enroll.initial]; exact ok.ids,ok.sizes,[],rfl,rfl⟩
  obtain ⟨u,q,eq,rx,sp,text⟩ := cur.scan (k := 16) rfl ok (pending a) w src
  obtain ⟨ax,dx,z,f,scan⟩ := (p.join q) s.ax s.dx s.zf s.cf
  have first : point s.toCore 0x11e4c0 s.reads s.ax 0 s.dx s.zf s.cf = s := by
    rw [← pc,← cx]; rfl
  rw [first] at scan
  have stack : u.sp = 0x11af90 := sp.trans a.ready.sp
  obtain ⟨before,after⟩ := call (st := st) (d := d) text stack j ax dx z f
  have front := scan.join before
  let y := point (saved u) 0x11e541 j ax 0 dx z f
  let v := point (pushed u) 0x11ec40 j ax 0 dx z f
  have len : 3+(7*16+work b.packets+8*(j-s.reads-(packets b.packets).length))+1 =
      price b s.reads j-3 := by unfold price; omega
  rw [len] at front
  have tr := front.join after
  rw [show price b s.reads j-3+3 = price b s.reads j by unfold price; omega] at tr
  obtain ⟨rows,active,zero⟩ := live a ok r (show u.sp = s.sp from sp) eq j ax dx z f
  obtain ⟨frame,clean,code⟩ := «protected» a front
  have bounds := count w
  refine ⟨y,v,window tr (.inr rfl),front,after,⟨u,ax,dx,z,f,stack,rfl,rfl⟩,⟨rfl,rfl,stored u⟩,
    ⟨rfl,rx,(run_effect tr.run).2.2.1⟩,bounds,cost ok bounds.2,?_,rows,active,zero,frame,clean,code⟩
  change u.base.m.mem = _
  rw [eq,full_mem s ok.maskFits]

#print axioms Loaded
#print axioms load

end FormLang.Architecture.ServiceResidentWitnessElf.Submit
