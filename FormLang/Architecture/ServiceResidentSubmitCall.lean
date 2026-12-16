import FormLang.Architecture.ServiceResidentSubmitProbe

namespace FormLang.Architecture.ServiceResidentWitnessElf.Submit
open Backend.X64
open ServicePilotWirePoll (Status)
open Sys.KResident hiding store
open Enroll (S Core machine point)
open ServiceResidentPacked (store write base place)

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

end FormLang.Architecture.ServiceResidentWitnessElf.Submit
