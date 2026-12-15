import FormLang.Architecture.ServicePlatformResetOperands
import FormLang.Architecture.ServicePlatformResetBranch
import FormLang.Architecture.ServicePlatformResetService
import FormLang.Architecture.ServicePlatformResetSetup
import FormLang.Architecture.ServicePlatformResetCuts
import FormLang.Architecture.ServicePlatformResetRange

/-! The decoded return from the serial row reaches the actual nested reset CALL.
The memory touch for the shift argument is part of the resulting CPU state. -/
namespace FormLang.Architecture.ServicePlatformReset
open Backend.X64 Backend.X64ShippedAccept BootByteWalk
open BootSerialReturn (S)
open ServicePlatformExitReport (Report entry)
open ServicePlatformResetStep (Path enter)

def target (t : S) : S := { t with x := entry t, pc := 0x100cb0 }

theorem path {m x t n i B lsr} (a : ServicePlatformExitSample.Sample x i)
    (txt : ServicePlatformYieldText.Text m)
    (code : ServiceLoader.block m 0x10050b 22 = BootSerialAccess.span staged 0x150b 22)
    (r : Report lsr B m x t n i) : Path m t (target t) 15 := by
  obtain ⟨v,hit,lo,hi,small⟩ := ServicePlatformResetOperands.inputs a r
  have p := ServicePlatformResetBranch.branch txt t r.pc v
  have q := ServicePlatformResetService.service txt t (BootInterrupt.classify t.x) r.charge
  have z := ServicePlatformResetSetup.setup code t
    (BootCallSite.call (BootInterrupt.classify t.x) 0x100307) hit lo hi small
  exact (p.trans q).trans z

#print axioms path
end FormLang.Architecture.ServicePlatformReset
