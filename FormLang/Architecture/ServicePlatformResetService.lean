import FormLang.Architecture.ServicePlatformResetStep
import FormLang.Architecture.ServicePlatformResetFlags

namespace FormLang.Architecture.ServicePlatformResetService
open Backend.X64 ServicePlatformResetStep
open ServicePlatformFrontSave (flags)

theorem service {m : BootByteWalk.Bytes} (txt : ServicePlatformYieldText.Text m)
    (t : BootSerialReturn.S) (x : XSt) (zero : x.r 2 = 0) :
    Path m {t with x := flags x false false, pc := 0x1002fd}
      {t with x := flags (BootCallSite.call x 0x100307) false true, pc := 0x10050b} 3 := by
  obtain ⟨test, jne, call⟩ := ServicePlatformResetDecode.service txt
  refine .step test ?_
  change Path m {t with x := flags x false (decide (x.r 2 % 2^64 = 0)), pc := 0x100300} _ 2
  rw [zero, ← ServicePlatformResetFlags.call]
  exact .step jne (.step call (.refl _))

/-- A nonzero low word selects the alternate branch, not a hardware failure. -/
theorem nonzero {m : BootByteWalk.Bytes} (txt : ServicePlatformYieldText.Text m)
    (t : BootSerialReturn.S) (x : XSt) (nz : x.r 2 % 2^64 ≠ 0) :
    Path m {t with x := flags x false false, pc := 0x1002fd}
      {t with x := flags x false false, pc := 0x100310} 2 := by
  obtain ⟨test, jne, _⟩ := ServicePlatformResetDecode.service txt
  refine .step test ?_
  change Path m {t with x := flags x false (decide (x.r 2 % 2^64 = 0)), pc := 0x100300} _ 1
  rw [decide_eq_false nz]
  exact .step jne (.refl _)

#print axioms service
#print axioms nonzero
end FormLang.Architecture.ServicePlatformResetService
