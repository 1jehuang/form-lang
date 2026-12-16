import FormLang.Architecture.ServiceResidentSubmitProbe
import FormLang.Architecture.ServiceResidentRing

namespace FormLang.Architecture.ServiceResidentWitnessElf.Submit
open Backend.X64
open ServicePilotWirePoll (Status)
open Sys.KResident hiding store
open Enroll (S Core machine point)
open ServiceResidentPacked (store write base place)
open Dispatch.Low (touch)

/-- Prime the pushed state with the two cache effects of the translated store. -/
def translated (y t : XSt) : XSt :=
  let v := Scheduler.prime t
  let u := touch (Scheduler.arguments .probe y) 0x11af88
  {v with m := {v.m with psc := u.m.psc, dc := u.m.dc}}

/-- A scheduler pick supplies the native path in the fixed resident projection. -/
theorem native {c : Core} {i ax dx : Nat} {z f : Bool} {w m call}
    (sp : c.sp = 0x11af90)
    (pick : Scheduler.Pick (machine (point (saved c) 0x11e541 i ax 0 dx z f)) w m call) :
    let y := machine (point (saved c) 0x11e541 i ax 0 dx z f)
    let t := machine (point (pushed c) 0x11ec40 i ax 0 dx z f)
    translated y t = Scheduler.enter .probe y ∧
      ∃ u v, Sys.KReady.X64.Native (translated y t) v u call.cost (22+16*call.probes) ∧
        v.m.mem (v.r RSP) = 0x11e550 ∧ w = Scheduler.takeFlag (exec1 .ret v) := by
  intro y t
  have eq : translated y t = Scheduler.enter .probe y := enter sp i ax dx z f
  obtain ⟨_, r, _, _, flag⟩ := pick.call
  obtain ⟨u, v, path, ra, ret⟩ := r.path
  refine ⟨eq, u, v, ?_, ra, flag.trans (congrArg Scheduler.takeFlag ret)⟩
  rw [eq]
  exact path

#print axioms native

end FormLang.Architecture.ServiceResidentWitnessElf.Submit
