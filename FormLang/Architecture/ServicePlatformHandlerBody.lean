import FormLang.Architecture.ServicePlatformExitSteps
import FormLang.Architecture.ServicePlatformExitReturn

namespace FormLang.Architecture.ServicePlatformHandlerBody
open Backend.X64 BootByteWalk ServicePlatformInitPC

private theorem inside {m p ins}
    (d : ServicePlatformInitDecode.Instruction m 0x100cb0 Scrub.reset p ins) :
    0x100cb0 ≤ rip 0x100cb0 Scrub.reset p ∧ rip 0x100cb0 Scrub.reset p < 0x100d14 := by
  have len : bpos Scrub.reset Scrub.reset.length = 100 := by decide
  have upper := d.bounds.2
  rw [len] at upper
  have pos := d.size
  exact ⟨d.bounds.1, by omega⟩

/-- Every live reset PC, including the final RET, lies in the reset block. -/
theorem reset {i m irq u y} (h : ServicePlatformExitCuts.Input i m irq u y) :
    ServicePlatformStep.Steps (fun pc _ => 0x100cb0 ≤ pc ∧ pc < 0x100d14)
      0x100cb0 u 0x100521 (ServicePlatformInitABI.back y) 11284 := by
  have path := ServicePlatformStepBody.liftPath (base := 0x100cb0)
    (C := fun pc _ => 0x100cb0 ≤ pc ∧ pc < 0x100d14) (by decide) h.path (by
      intro pc b j pre
      obtain ⟨_,_,_,_,ins,d,_⟩ := ServicePlatformExitCuts.cut_at h pre
      exact ⟨inside d,ins,d⟩)
  obtain ⟨_,_,_,_,_,d,_⟩ := ServicePlatformExitCuts.cut_at h h.path
  exact path.trans (ServicePlatformStep.Steps.one (inside d) (ServicePlatformExitReturn.step_at h))

#print axioms reset
end FormLang.Architecture.ServicePlatformHandlerBody
