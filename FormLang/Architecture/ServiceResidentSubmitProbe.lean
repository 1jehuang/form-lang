import FormLang.Architecture.ServiceResidentSubmitDispatch

namespace FormLang.Architecture.ServiceResidentWitnessElf.Submit
open Backend.X64
open ServicePilotWirePoll (Status)
open Sys.KResident hiding store
open Enroll (S Core machine point)
open Dispatch.Low (Hit touch put translate)

private theorem call_eq (x : XSt) (ra a : Nat) (slot : x.r RSP - 8 = a)
    (hit : Hit x.m a true) :
    BootCallSite.call x ra = (put (touch x a) a ra).set RSP a := by
  subst a
  let s := (x.set 0 ra).set RSP (x.r RSP - 8)
  have eq : s.m.reg RSP = x.r RSP - 8 := by change s.r RSP = _; simp [s]
  have val : s.m.reg 0 = ra := by change s.r 0 = _; simp [s,RSP]
  have tr := translate (m := s.m) (a := x.r RSP - 8) (w := true) hit
  have regs : X86.upd s.m.reg 0 (x.r 0) = X86.upd x.m.reg RSP (x.r RSP - 8) := by
    funext k
    by_cases h : k = 0 <;> simp [s,XSt.set,XSt.r,X86.upd,h,RSP] <;> rfl
  change (x86 (.st RSP 0) s).set 0 (x.r 0) = _
  simp only [x86,X86.step,eq,tr,val,XSt.set,regs]
  rfl

/-- The translated push additionally touches the pre-store paging and data caches. -/
theorem enter {c : Core} (sp : c.sp = 0x11af90) (i ax dx : Nat) (z f : Bool) :
    let x := machine (point (saved c) 0x11e541 i ax 0 dx z f)
    let y := Scheduler.prime (machine (point (pushed c) 0x11ec40 i ax 0 dx z f))
    let t := touch (Scheduler.arguments .probe x) 0x11af88
    { y with m := { y.m with psc := t.m.psc, dc := t.m.dc } } = Scheduler.enter .probe x := by
  intro x y t
  let u := Scheduler.arguments .probe x
  have slot : u.r RSP - 8 = 0x11af88 := by change c.sp - 8 = _; rw [sp]
  have hit : Hit u.m 0x11af88 true := (Scheduler.warm x).stack _ (by decide) (by decide) true
  have regs : y.m.reg = X86.upd u.m.reg RSP 0x11af88 := by
    funext k
    match k with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 | _+16 => rfl
  rw [Scheduler.enter,call_eq u _ _ slot hit]
  exact congrArg (fun r => { y with m := { y.m with reg := r, psc := t.m.psc, dc := t.m.dc } }) regs

#print axioms enter

end FormLang.Architecture.ServiceResidentWitnessElf.Submit
