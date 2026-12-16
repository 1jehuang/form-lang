import FormLang.Architecture.ServiceResidentMaskCycle
import FormLang.Architecture.ServiceResidentMaskLow
import FormLang.Architecture.ServiceResidentMaskFirst

namespace FormLang.Architecture.ServiceResidentWitnessElf.Mask
open Backend.X64 Sys.KResident
open ServicePilotWirePoll (Status)
open Enroll (S Core machine point)

open ServiceResidentIdle

variable {st d : Status} {f : Supply} {x : XSt} {s t u : S} {c : Core} {p i j n : Nat}

/-- Consume the registers in the given machine, rather than choosing
an initial tuple for AX, DX or the flags. -/
theorem At.applyTo {q a b : Nat} (h : At st d n s.toCore p s.reads a c q j b)
    (pc : s.pc = p) (cx : s.cx = a) (f : Supply) :
    ∃ t, Path st d f n s t ∧ t.toCore = c ∧ t.pc = q ∧ t.reads = j ∧ t.cx = b := by
  subst p a
  obtain ⟨v,w,g,h,e⟩ := h s.ax s.dx s.zf s.cf
  exact ⟨_, .cpu e, rfl,rfl,rfl,rfl⟩

/-- Control point before a low-byte sample or the interrupt CALL. -/
structure Waiting (x : XSt) (s t : S) : Prop where
  held : Held x t.toCore
  rx : t.rx = s.rx
  mask : t.r15 = s.r15
  one : t.cx = 1

def lowCost (n : Nat) := if n = 0 then 0 else 8*n+4
def lowPC (n : Nat) := if n = 0 then 0x11e428 else 0x11e484
def idleSteps (n : Nat) := if n = 0 then 10 else 6

theorem mode (h : Held x c) (core : t.toCore = called c) (pc : t.pc = 0x1005f9) :
    Mode (trap t) ∧ (trap t).mem (trap t).rsp = 0x11e484 := by
  have sp : (trap t).rsp = 0x11af88 / 8 := by
    change t.toCore.sp / 8 = _; rw [core]; rfl
  have addr : (trap t).mem (trap t).rsp = 0x11e484 := by
    rw [sp]
    change t.toCore.base.m.mem (8 * (0x11af88 / 8)) = _
    rw [core]; rfl
  refine ⟨⟨pc,rfl,by simp [ServicePilotTimerDeliver.ifSet, trap],?_,.inr addr,?_,?_,?_⟩,addr⟩
  · change t.toCore.base.m.mem (8*(0x109000 / 8)) = _
    rw [core]; exact h.idle
  all_goals rw [sp] <;> decide

theorem Waiting.miss {m : Nat} (a : Waiting x s t) (pc : t.pc = lowPC m)
    (bad : Mask.miss st t.reads) (d : Status) (f : Supply) :
    ∃ u, Path st d f (idleSteps m) t u ∧ Waiting x s u ∧ u.pc = 0x11e47f ∧
      u.reads = t.reads+1 := by
  have h := a.held
  by_cases e : m = 0
  · rw [lowPC, ite_eq_left e] at pc
    obtain ⟨v,path,core,q,r,cx⟩ := (sleep (d := d) h.text h.bx bad).applyTo pc a.one f
    rw [idleSteps, ite_eq_left e]
    refine ⟨v,path,⟨?_,?_,?_,cx⟩,q,r⟩
    · rw [core]; exact ⟨h.sp,h.bx,h.tx,h.bp,h.text,h.idle,h.saved⟩
    · change v.toCore.rx = _; rw [core]; exact a.rx
    · change v.toCore.r15 = _; rw [core]; exact a.mask
  · rw [lowPC, ite_eq_right e] at pc
    obtain ⟨v,path,core,q,r,cx⟩ := (quiet (d := d) h.text h.bx bad).applyTo pc a.one f
    rw [idleSteps, ite_eq_right e]
    refine ⟨v,path,⟨?_,?_,?_,cx⟩,q,r⟩
    · rw [core]; exact h
    · change v.toCore.rx = _; rw [core]; exact a.rx
    · change v.toCore.r15 = _; rw [core]; exact a.mask

#print axioms At.applyTo
#print axioms mode
#print axioms Waiting.miss

end FormLang.Architecture.ServiceResidentWitnessElf.Mask