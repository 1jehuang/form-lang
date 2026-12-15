import FormLang.Architecture.ServicePlatformInt

namespace FormLang.Architecture.ServicePlatformYieldCache
open Backend.X64 Backend.X64ShippedAccept Backend.X64ShippedPaired

/-- Change to the staged warm supervisor view, not a cache transition on `x`. -/
def projectAt (i : Bool) (x : XSt) : XSt :=
  let k := BootExitContext.kernel staged i
  {k with m := {k.m with reg := x.m.reg, mem := x.m.mem}, df := x.df, cf := x.cf, zf := x.zf}

def project (x : XSt) : XSt := projectAt false x

private theorem transfer (i : Bool) (x k u : XSt)
    (ctx : BootInterrupt.Context (ServiceExitGate.supervisor k u) i)
    (a : x.r 7 = BootPair.token i) (b : x.r 6 = BootPair.token (!i))
    (v : x.r 2 = BootPair.resume i (!i)) (sp : x.r RSP = BootInterrupt.frame i) (df : x.df = false) :
    BootCallSite.Ready
      {k with m := {k.m with reg := x.m.reg, mem := x.m.mem}, df := x.df, cf := x.cf, zf := x.zf}
      i (!i) := by
  refine ⟨a,b,v,?_,df,ctx.stackPage,ctx.jobs i true,ctx.jobs (!i) false,ctx.resultPage⟩
  cases i <;> exact sp

theorem ready_at (i : Bool) (x : XSt)
    (a : x.r 7 = BootPair.token i) (b : x.r 6 = BootPair.token (!i))
    (v : x.r 2 = BootPair.resume i (!i)) (sp : x.r RSP = BootInterrupt.frame i) (df : x.df = false) :
    BootCallSite.Ready (projectAt i x) i (!i) := by
  have cert := Backend.X64StagedPolicy.staged_certificate staged_paired staged_receipt
  have h := BootExitContext.from_record (i := i) cert (BootExitContext.user staged i)
    (fun _ => rfl)
  exact transfer i x _ _ h.toContext a b v sp df

theorem ready (x : XSt) (a : x.r 7 = 0x109000) (b : x.r 6 = 0x113000)
    (v : x.r 2 = 0x109000) (sp : x.r RSP = 0x10cf50) (df : x.df = false) :
    BootCallSite.Ready (project x) false true :=
  ready_at false x a b v sp df

end FormLang.Architecture.ServicePlatformYieldCache
