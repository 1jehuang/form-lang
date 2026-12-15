import FormLang.Architecture.ServicePlatformFinalTail

namespace FormLang.Architecture.ServicePlatformDoneEntry
open Backend.X64 Backend.X64ShippedAccept BootByteWalk BootCallSite

structure Ready (x : XSt) : Prop where
  sp : x.r RSP = BootWrapped.stack true + 8
  df : x.df = false
  hit : Dispatch.Low.Hit x.m (BootWrapped.stack true) true

private theorem load {a : XSt} (h : Ready a) (read : Dispatch.Low.Hit a.m (a.m.reg 0) false) :
    Ready (exec1 (.ld 0 0) a) := by
  have tr := Dispatch.Low.translate read
  simp only [exec1,x86,X86.step,tr]
  exact ⟨h.sp,h.df,h.hit⟩

private theorem tested {x : XSt} (h : Ready x) : Ready (exec1 (.test 0) x) :=
  ⟨h.sp,h.df,h.hit⟩

private theorem reloadReady (c : Site) {z : XSt} (sp : z.r RSP = BootWrapped.stack true)
    (df : (exec1 .ret z).df = false)
    (hit : Dispatch.Low.Hit z.m (BootWrapped.stack true) true)
    (read : Dispatch.Low.Hit z.m c.reload false) : Ready (reload c z) := by
  let a := (exec1 .ret z).set 0 c.reload
  have ha : Ready a := ⟨congrArg (· + 8) sp, df, hit⟩
  exact tested (load ha read)

private theorem afterReload {z : XSt} (sp : z.r RSP = BootWrapped.stack true)
    (df : (exec1 .ret z).df = false)
    (hit : Dispatch.Low.Hit z.m (BootWrapped.stack true) true)
    (read : Dispatch.Low.Hit z.m service.reload false) :
    Ready (ServicePlatformExitReset.output z) := by
  exact reloadReady service sp df hit read

theorem dispatch {x z k} (h : BootCallSite.Ready x true false)
    (path : XSteps Dispatch.program 0 (issue service x) 24 z k) :
    Ready (ServicePlatformExitReset.output z) := by
  obtain ⟨_,en,sv,_,_,read⟩ := prepare h
  obtain ⟨_,sp,_,_,call⟩ := issued h
  obtain ⟨w,run,stop,zsp,_,_,ret,_,stable⟩ := Dispatch.Low.wrapped_stable en _ sv
  obtain ⟨rfl,_⟩ := ret_det stop path run
  exact afterReload (zsp.trans sp) ret.2.2.2 (stable.hit (call.hit (h.page true))) (stable.hit read)

theorem ready {ram : Bytes} {zr : XSt} {a : ServicePlatformIntRun.Event} {u : Sys.X86Trap.St}
    {s : XSt} {m : Bytes} {gf : Nat → Nat} {e : ServicePlatformIntRun.Event}
    {B : Nat} {lsr : Nat → Nat} {p : ServiceRun.Pair staged B lsr}
    {t : BootSerialReturn.S} {n : Nat} {y z : XSt}
    (d : ServicePlatformFinalGate.Gate ram zr a u s m gf e)
    (o : ServicePlatformFinalTail.Done p zr a s e t n y z) :
    Ready (ServicePlatformExitReset.output z) := by
  have h := ServiceDispatch.ready d.sample.incoming o.report.ready o.retired.effect
  exact dispatch h o.retired.branch.run

#print axioms dispatch
#print axioms ready
end FormLang.Architecture.ServicePlatformDoneEntry
