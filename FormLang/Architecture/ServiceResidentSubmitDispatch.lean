import FormLang.Architecture.ServiceResidentSubmitRun
import FormLang.Architecture.ServiceResidentRingEnter

namespace FormLang.Architecture.ServiceResidentWitnessElf.Submit
open Backend.X64
open ServicePilotWirePoll (Status)
open Sys.KResident hiding store
open Enroll (S Core machine point)
open ServiceResidentPacked (store write base place)

variable {st d : Status} {c : Core} {i : Nat}

/-- The pre-CALL controller state with R14D taking the zero result. -/
def saved (c : Core) := { c with base := c.base.set 14 0 }

def args (c : Core) := { saved c with si := 64, di := 16 }

def pushed (c : Core) := { args c with
    sp := 0x11af88, base := (saved c).base.setM 0x11af88 0x11e550 }

/-- Split the resident projection immediately after MOV R14D, ECX, before argument setup. -/
theorem call {c : Core} {st d : Status} (t : Text c.base.m.mem) (sp : c.sp = 0x11af90)
    (i ax dx : Nat) (z f : Bool) :
    Trail st d 1 (point c 0x11e53e i ax 0 dx z f) (point (saved c) 0x11e541 i ax 0 dx z f) ∧
    Trail st d 3 (point (saved c) 0x11e541 i ax 0 dx z f) (point (pushed c) 0x11ec40 i ax 0 dx z f) := by
  constructor
  · refine logStep (at_11e53e t) rfl (by unfold site; decide) rfl trivial ?_
    rfl
  · refine logStep (at_11e541 t) rfl (by unfold site; decide) rfl trivial ?_
    refine logStep (at_11e546 t) rfl (by unfold site; decide) rfl trivial ?_
    refine logStep (at_11e54b t) rfl (by unfold site; decide) rfl sp ?_
    have slot : before c.sp 8 = 0x11af88 := by rw [sp]; rfl
    simp only [Trail,act,point,pushed,args,saved,slot]
    rfl

#print axioms call

theorem dispatch (t : Text c.base.m.mem) (sp : c.sp = 0x11af90) :
    At st d 4 c 0x11e53e i 0 (pushed c) 0x11ec40 i 0 := by
  intro ax dx z f
  obtain ⟨head,tail⟩ := call (st := st) (d := d) t sp i ax dx z f
  exact ⟨ax,dx,z,f,head.join tail⟩

/-- No translation assumption is needed for the byte-projected push.
The translated scheduler supplies its own warm mapping separately. -/
theorem stored (c : Core) : (pushed c).sp = 0x11af88 ∧
    (pushed c).base.m.mem 0x11af88 = 0x11e550 ∧
    (pushed c).si = 64 ∧ (pushed c).di = 16 ∧ (pushed c).base.r 14 = 0 := by
  simp [pushed,args,saved,X86.upd]

#print axioms dispatch
#print axioms stored

end FormLang.Architecture.ServiceResidentWitnessElf.Submit
