import FormLang.Architecture.ServicePlatformBack

namespace FormLang.Architecture.ServicePlatformRejoinGuest
open Backend.X64 Backend.X64ShippedAccept
open BootCallSite (reload service)
open ServicePlatformFirstFrame (observed)

variable {x : XSt} {scratch : Sys.X86Trap.St} {gf : Nat → Nat} {retire : BootInterrupt.Hook}
  {B : Nat} {lsr : Nat → Nat} {o : ServicePlatformFirstResume.Output}
  {e : ServicePlatformIntRun.Event} {w : XSt} {q : ServicePlatformFirstResume.Output}
  {irq y z : XSt} {u : Sys.X86Trap.St} {x' y' z' : XSt} {w' t : Sys.X86Trap.St}
  {p : ServiceRun.Pair staged B lsr} {code : ByteArray}
  (l : ServicePlatformPeerEntry.Linked p code x scratch gf retire o e w q irq y z u x' y' z' w' t)

private theorem resume_mem (base : XSt) (s : Sys.X86Trap.St) (old new : Nat → Nat) :
    Guest.Shim.resume {base with m := {base.m with mem := new}} s =
      let a := Guest.Shim.resume {base with m := {base.m with mem := old}} s
      {a with m := {a.m with mem := new}} := rfl

include l

/-- Observing the TSS and replacing frame memory preserve every resumed register. -/
theorem project (m : BootByteWalk.Bytes) (mem : Nat → Nat) :
    p.a.guest.x = Guest.Shim.resume (ServiceRun.firstUser staged (reload service z').m.mem)
      (observed m {w' with mem := mem}) :=
  l.2.2.2.1.2.2.2.2.2.2.2.1

/-- Changing the user memory changes only the paired guest's memory. -/
theorem rebase (m : BootByteWalk.Bytes) (mem memNew : Nat → Nat) :
    Guest.Shim.resume (ServiceRun.firstUser staged memNew) (observed m {w' with mem := mem}) =
      {p.a.guest.x with m := {p.a.guest.x.m with mem := memNew}} := by
  refine Eq.trans ?_ (congrArg (fun a : XSt => {a with m := {a.m with mem := memNew}})
    (project l m mem).symm)
  exact resume_mem (BootExitContext.user staged false)
    (observed m {w' with mem := mem}) (reload service z').m.mem memNew

/-- Observing the TSS and replacing frame memory preserve every resumed register of B. -/
theorem second_project (m : BootByteWalk.Bytes) (mem : Nat → Nat) :
    p.d.guest.x = Guest.Shim.resume (BootSecondEntry.user staged p.a.out.m.mem)
      (observed m {t with mem := mem}) :=
  l.2.2.2.1.2.2.2.2.2.2.2.2.2.2.2.2

/-- Changing the user memory changes only the second guest's memory. -/
theorem second_rebase (m : BootByteWalk.Bytes) (mem memNew : Nat → Nat) :
    Guest.Shim.resume (BootSecondEntry.user staged memNew) (observed m {t with mem := mem}) =
      {p.d.guest.x with m := {p.d.guest.x.m with mem := memNew}} := by
  refine Eq.trans ?_ (congrArg (fun a : XSt => {a with m := {a.m with mem := memNew}})
    (second_project l m mem).symm)
  exact resume_mem (BootExitContext.user staged true)
    (observed m {t with mem := mem}) p.a.out.m.mem memNew

end FormLang.Architecture.ServicePlatformRejoinGuest
