import FormLang.Architecture.ServicePlatformHandlerBody
import FormLang.Architecture.ServicePlatformExitSample

namespace FormLang.Architecture.ServicePlatformSettleInput
open Backend.X64 Backend.X64ShippedAccept
open ServicePlatformInitABI (back)

theorem ready {i m irq u y} (s : ServicePlatformExitSample.Sample irq i)
    (h : ServicePlatformExitCuts.Input i m irq u y) :
    (back y).r 3 = BootPair.token i ∧ (back y).df = false ∧
    (back y).r RSP = Scrub.Low.stack (ServiceHandoff.jobId i) + 8 ∧
    (back y).m.mem (BootPair.token i + 24) = 8 * Sys.KBootQuota.data i ∧
    (back y).m.mem ((back y).r RSP + 8) = 0x100307 ∧ Dispatch.Low.Stable irq (back y) := by
  have r := h.effect
  have rd := h.ready
  have sp : (back y).r RSP = Scrub.Low.stack (ServiceHandoff.jobId i) + 8 :=
    congrArg (· + 8) r.sp
  refine ⟨(r.savedRegs 3 (by decide)).trans rd.job, r.df.trans rd.df, sp, ?_, ?_,
    (rd.stable.trans r.stable).trans ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩⟩
  · exact (ServiceDispatch.record (i := i) r i 24 (by decide)).trans
      (((BootTraceSample.metadata_eq staged_receipt (rd.metadata i s.metadata)).1).trans
        (by cases i <;> rfl))
  · have saved := rd.outerRet
    rw [rd.sp] at saved
    rw [sp]
    refine (r.frame _ (.inr (by cases i <;> decide)) ?_).trans saved
    intro k hk
    simp only [Scrub.Low.stack, Scrub.Low.first, Sys.KBootPages.root]
    omega

theorem clear {i m irq u y} (h : ServicePlatformExitCuts.Input i m irq u y)
    (k : Nat) (hk : k < 1024) : (back y).m.mem (8 * Sys.KBootQuota.data i + 8 * k) = 0 := by
  have zero := h.effect.clear k hk
  rw [Nat.mul_add] at zero
  cases i <;> exact zero

#print axioms ready
#print axioms clear
end FormLang.Architecture.ServicePlatformSettleInput
