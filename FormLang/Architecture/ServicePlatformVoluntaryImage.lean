import FormLang.Architecture.ServicePlatformYieldDispatch

namespace FormLang.Architecture.ServicePlatformVoluntaryImage
open Backend.X64 BootCallSite
open BootPair (token)
open BootInterrupt (frame)
open BootWrapped (stack)
open ServicePlatformInitBytes (byte)

/-- Only aligned input words contribute to the byte view after dispatch. -/
theorem bytes {o e c i w a z} (s : ServicePlatformYieldState.State o e i)
    (d : ServicePlatformYieldDispatch.Dispatched o e w i)
    (call : ServicePlatformYieldCall.Called o e c i) (r : BootCallSite.Ready a i true)
    (reg : a.m.reg = c.args.m.reg) (align : ∀ p, p%8 = 0 → a.m.mem p = c.args.m.mem p)
    (path : XSteps Dispatch.program 0 (issue service a) 24 z 22)
    (ret : (reload service z).r 0 = BootPair.token (!i)) :
    ServicePlatformInitBytes.byte (reload service z) = ServicePlatformInitBytes.byte w := by
  obtain ⟨slot,mem⟩ : (reload service z).m.mem (token i) = token i ∧
      ∀ p, (p < stack i - 48 ∨ frame i ≤ p) → p ≠ token i → p ≠ 0x101130 →
        (reload service z).m.mem p = a.m.mem p := by
    cases i <;> exact ServiceResume.published r path
  obtain ⟨_,ra,spill⟩ := ServicePlatformYieldSpill.spills_at i r path
  have words (p : Nat) (al : p%8 = 0) : (reload service z).m.mem p = w.m.mem p := by
    by_cases job : p = token i
    · rw [job,slot,d.image.slot]
    by_cases res : p = 0x101130
    · rw [res,ServicePlatformYieldStep.result_at i r path ret,d.image.result]
    have kept (away : p < stack i - 48 ∨ frame i ≤ p) :=
      (mem p away job res).trans ((align p al).trans (congrFun call.saved p))
    by_cases far : p < stack i - 48 ∨ frame i + 120 ≤ p
    · rw [kept (by omega),d.image.unchanged p al far job res]
      exact ServicePlatformYieldTrace.outside_at i _ _ _ (by omega)
    rcases ServicePlatformYieldImage.stack_cases_at i al (by omega) (by omega) with
      ⟨j,hj,eq⟩ | eq | ⟨k,hk,eq⟩
    · rw [eq,spill j hj,d.image.spills j hj,← call.projected,XSt.r,XSt.r,reg]
    · rw [eq,ra,d.image.ra]
    · have len : BootInterrupt.regs.length = 15 := rfl
      rw [kept (by omega),eq,d.image.pushed k hk]
      exact ServicePlatformYieldTrace.registers_at s.input _ k hk
  funext v
  rw [byte,byte,words _ (by omega)]

#print axioms bytes

end FormLang.Architecture.ServicePlatformVoluntaryImage
