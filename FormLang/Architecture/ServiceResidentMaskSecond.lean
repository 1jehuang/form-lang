import FormLang.Architecture.ServiceResidentMaskStages
import FormLang.Architecture.ServiceResidentMaskHigh
import FormLang.Architecture.ServiceResidentMaskKeep
import FormLang.Architecture.ServiceResidentMaskRead

namespace FormLang.Architecture.ServiceResidentWitnessElf.Mask
open Backend.X64 Sys.KResident
open ServicePilotWirePoll (Status)
open Enroll (S Core machine point)

variable {st d : Status} {f : Supply} {x : XSt} {s t : S} {i j n : Nat}

theorem Half.full_ports (a : Half x d s t) (poll : Traffic.Poll st t.reads (.rx (d t.rx)) j true) :
    0 < j-t.reads ∧ j-t.reads ≤ 1000000 ∧
    ∃ u, Path st d f (pollCost (j-t.reads)+8) t u ∧ Full x d s u ∧ u.reads = j ∧ u.bx = 0x3fd ∧ u.r12 = 0x3f8 := by
  obtain ⟨pos, bound, high⟩ := high_ok (d := d) (c := t.toCore) a.text a.bx poll
  let c := later t.toCore (j-t.reads-1)
  have props : c.base = t.base ∧ c.sp = 0x11af90 ∧ c.bp = 0x11afcf ∧
      c.bx = 0x3fd ∧ c.r12 = 0x3f8 ∧ c.rx = s.rx+1 ∧ c.r15 = s.r15 := by
    unfold c later
    split <;> exact ⟨rfl,a.sp,a.bp,a.bx,a.data,a.rx,a.mask⟩
  obtain ⟨base,sp,bp,bx,data,rx,mask⟩ := props
  have text : Text c.base.m.mem := by rw [base]; exact a.text
  have load := byte (st := st) (d := d) (i := j) (cx := 0) text sp (.inr bp) data
  rw [ite_eq_right (by omega : c.bp ≠ 0x11afce)] at load
  have cost : (if j-t.reads-1 = 0 then 6 else 9) = (if j-t.reads = 1 then 6 else 9) := by
    split <;> split <;> omega
  rw [cost] at high
  have joined := high.join load
  rw [← a.pc] at joined
  have start : point t.toCore t.pc t.reads t.ax 0 t.dx t.zf t.cf = t := by rw [← a.zero]; rfl
  obtain ⟨ax,dx,z,g,run⟩ := joined t.ax t.dx t.zf t.cf
  rw [start] at run
  refine ⟨pos,bound,_,.cpu run,⟨rfl,rfl,sp,text.got (.inr bp),?_,congrArg Nat.succ rx,mask,?_⟩,rfl,bx,data⟩
  · exact a.saved.transport fun p lo _ => run.keep p (by unfold Away; omega)
  · obtain ⟨y,low⟩ := a.low
    change Enroll.maskAt (ServiceResidentPacked.store c.base c.bp (d c.rx)).m.mem 0x11afce = _
    rw [base,low,bp,rx]
    exact readback y _ _

theorem Half.full (a : Half x d s t) (poll : Traffic.Poll st t.reads (.rx (d t.rx)) j true) :
    0 < j-t.reads ∧ j-t.reads ≤ 1000000 ∧
    ∃ u, Path st d f (pollCost (j-t.reads)+8) t u ∧ Full x d s u ∧ u.reads = j := by
  obtain ⟨pos,bound,u,p,h,r,_⟩ := a.full_ports (f := f) poll
  exact ⟨pos,bound,u,p,h,r⟩

#print axioms Half.full_ports
#print axioms Half.full

end FormLang.Architecture.ServiceResidentWitnessElf.Mask
