import FormLang.Architecture.ServicePlatformVoluntaryRegs

namespace FormLang.Architecture.ServicePlatformVoluntaryContext
open Backend.X64

private theorem stable (x : XSt) :
    Dispatch.Low.Stable (ServicePlatformRouteSample.called x) (ServicePlatformVoluntaryRegs.exit x) := by
  have front : Dispatch.Low.Stable (ServicePlatformRouteSample.called x)
      (ServicePlatformVoluntaryTrace.ready x) := by
    unfold ServicePlatformVoluntaryTrace.ready ServicePlatformFrontFields.cpu
    generalize ServicePlatformRouteSample.called x = z
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  refine front.trans ?_
  unfold ServicePlatformVoluntaryRegs.exit ServicePlatformVoluntaryRegs.after
  generalize ServicePlatformVoluntaryTrace.ready x = a
  refine Dispatch.Low.Stable.trans (u := exec1 .ret a) ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩ ?_
  generalize exec1 .ret a = b
  refine Dispatch.Low.Stable.trans (u := ServicePlatformVoluntaryClassify.args b)
    ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩ ?_
  generalize ServicePlatformVoluntaryClassify.args b = c
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem context {x i} (h : BootInterrupt.Incoming x i) :
    let y := ServicePlatformVoluntaryRegs.exit x
    BootInterrupt.Context y i ∧ y.m.cr3 = x.m.cr3 := by
  have l : BootTraceSample.Layout x (ServicePlatformRouteSample.called x) i :=
    BootTraceSample.layout h BootSerialAccess.outer.ra
  have s := l.stable.trans (stable x)
  exact ⟨⟨fun w => s.hit (h.stackPage w), fun j w => s.hit (h.jobs j w),
    fun w => s.hit (h.resultPage w)⟩, s.cr3⟩

#print axioms context
end FormLang.Architecture.ServicePlatformVoluntaryContext
