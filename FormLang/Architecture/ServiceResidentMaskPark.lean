import FormLang.Architecture.ServiceResidentMaskWait
import FormLang.Architecture.ServiceResidentMaskWake
import FormLang.Architecture.ServiceResidentMaskEntry

namespace FormLang.Architecture.ServiceResidentWitnessElf.Mask
open Backend.X64 Sys.KResident
open ServicePilotWirePoll (Status)
open Enroll (S Core machine point)

open ServiceResidentIdle (Mode)
open Traffic (Quiet)

variable {s t u : S} {st d : Status} {f : Supply} {x : XSt} {n : Nat}

structure Parked (s : S) : Prop where
  pc : s.pc = 0x1005f9
  sp : s.sp = 0x11af88
  pos : 0 < s.reads
  mode : Mode (trap s)
  caller : (trap s).mem (trap s).rsp = 0x11e484

theorem Waiting.park (a : Waiting x s t) (pc : t.pc = lowPC n) (q : Mask.miss st t.reads)
    (d : Status) (f : Supply) :
    ∃ v, Path st d f (idleSteps n+1) t v ∧ Parked v ∧ v.reads = t.reads+1 ∧
      v.rx = s.rx ∧ v.r15 = s.r15 ∧ v.cx = 1 ∧ v.bx = 0x3fd ∧ v.r12 = 0x3f8 ∧ v.bp = 0x11afce := by
  obtain ⟨u,p,wait,atCall,read⟩ := a.miss pc q d f
  obtain ⟨v,e,core,h,i,b⟩ := (call (d := d) (st := st) wait.held.text wait.held.sp).applyTo atCall wait.one f
  obtain ⟨m,r⟩ := mode wait.held core h
  have sp : v.sp = 0x11af88 := by change v.toCore.sp = _; rw [core]; rfl
  refine ⟨v,p.join e,⟨h,sp,by omega,m,r⟩,i.trans read,?_,?_,b,?_⟩
  · change v.toCore.rx = _; rw [core]; exact wait.rx
  · change v.toCore.r15 = _; rw [core]; exact wait.mask
  · change v.toCore.bx = _ ∧ v.toCore.r12 = _ ∧ v.toCore.bp = _
    rw [core]
    exact ⟨wait.held.bx,wait.held.tx,wait.held.bp⟩

theorem Waiting.cycle (a : Waiting x s t) (pc : t.pc = lowPC n) (q : Mask.miss st t.reads)
    (d : Status) (en : Offered f t.reads) :
    ∃ v, Path st d f (idleSteps n+1+1) t v ∧ Waiting x s v ∧ v.pc = 0x11e484 ∧
      v.reads = t.reads+1 := by
  obtain ⟨v,p,k,r,rx,mask,cx,bx,tx,bp⟩ := a.park pc q d f
  have ok : Offered f (v.reads-1) := by rw [r]; exact en
  obtain ⟨y,ret,run⟩ := wake k.mode ok
  have path := p.join (.irq k.pc k.sp k.pos k.mode k.caller ok run)
  have keep := path.keep
  have sp : (restore v y).sp = 0x11af90 := by
    change 8*y.rsp = _; rw [ret.stack]; change 8*(v.sp/8+1) = _; rw [k.sp]
  have old := a.held
  have saved := old.saved.transport (z := (restore v y).base)
    (fun i lo hi => keep i (by unfold Away; omega))
  refine ⟨_,path,⟨⟨sp,bx,tx,bp,
    old.text.keep keep,?_,saved⟩,rx,mask,cx⟩,ret.pc.trans k.caller,r⟩
  exact (keep 0x109000 (by unfold Away; decide)).trans old.idle

#print axioms Waiting.park
#print axioms Waiting.cycle

end FormLang.Architecture.ServiceResidentWitnessElf.Mask