import FormLang.Architecture.ServicePlatformSettleRun
import FormLang.Architecture.ServicePlatformHandlerPart

namespace FormLang.Architecture.ServicePlatformSettleReload
open Backend.X64 ServicePlatformResetDecode
open ServicePlatformSettleStep (atPC)

def args (x : XSt) :=
  ServicePlatformInitABI.tested (((x.set 7 (x.r 3)).set 6 (x.m.mem (x.r 3 + 16))).set 2 0)

set_option maxRecDepth 4096 in
theorem reload {m} (txt : ServicePlatformYieldText.Text m) (lsr : Nat → Nat)
    (t : BootSerialReturn.S) (x : XSt) :
    ServicePlatformSettleRun.run lsr m 3 (atPC t x 0x100307) =
      some (atPC t (args x) 0x100310) := by
  have code : fetch m 0x100307 = some (.job, 3) ∧
      fetch m 0x10030a = some (.peer, 4) ∧ fetch m 0x10030e = some (.zero, 2) := by
    simp (config := { decide := true }) only [fetch, txt.interrupt, ↓reduceIte]
  apply ServicePlatformSettleRun.extend
  apply ServicePlatformHandlerPart.setup
  exact .step code.1 (.step code.2.1 (.step code.2.2 (.refl _)))

theorem stop (lsr : Nat → Nat) (m : BootByteWalk.Bytes) (s : BootSerialReturn.S)
    (pc : s.pc = 0x100310) : ServicePlatformSettleRun.step lsr m s = none := by
  simp only [ServicePlatformSettleRun.step, ServicePlatformHandlerStep.step,
    ServicePlatformHandlerStep.decode, pc]
  rfl

#print axioms reload
#print axioms stop
end FormLang.Architecture.ServicePlatformSettleReload
