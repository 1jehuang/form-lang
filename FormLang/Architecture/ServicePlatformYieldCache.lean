import FormLang.Architecture.ServicePlatformInt

namespace FormLang.Architecture.ServicePlatformYieldCache
open Backend.X64 Backend.X64ShippedAccept Backend.X64ShippedPaired

/-- Change to the staged warm supervisor view, not a cache transition on `x`. -/
def project (x : XSt) : XSt :=
  let k := BootExitContext.kernel staged false
  {k with m := {k.m with reg := x.m.reg, mem := x.m.mem}, df := x.df, cf := x.cf, zf := x.zf}

private theorem transfer (x k u : XSt) (ctx : BootInterrupt.Context (ServiceExitGate.supervisor k u) false)
    (a : x.r 7 = 0x109000) (b : x.r 6 = 0x113000)
    (v : x.r 2 = 0x109000) (sp : x.r RSP = 0x10cf50) (df : x.df = false) :
    BootCallSite.Ready
      {k with m := {k.m with reg := x.m.reg, mem := x.m.mem}, df := x.df, cf := x.cf, zf := x.zf}
      false true :=
  ⟨a,b,v,sp,df,ctx.stackPage,ctx.jobs false true,ctx.jobs true false,ctx.resultPage⟩

theorem ready (x : XSt) (a : x.r 7 = 0x109000) (b : x.r 6 = 0x113000)
    (v : x.r 2 = 0x109000) (sp : x.r RSP = 0x10cf50) (df : x.df = false) :
    BootCallSite.Ready (project x) false true := by
  have cert := Backend.X64StagedPolicy.staged_certificate staged_paired staged_receipt
  have h := BootExitContext.from_record (i := false) cert (BootExitContext.user staged false)
    (fun _ => rfl)
  exact transfer x _ _ h.toContext a b v sp df

end FormLang.Architecture.ServicePlatformYieldCache
