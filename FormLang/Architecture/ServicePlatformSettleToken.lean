import FormLang.Architecture.ServicePlatformSettleFrame
import FormLang.Architecture.ServicePlatformSettlePair

namespace FormLang.Architecture.ServicePlatformSettleToken
open Backend.X64
open BootByteWalk (word)
open ServicePlatformSettleReload (args)
open ServicePlatformSettleOuter (result)

variable {lsr m irq t j i y z u v n f g}
    (tr : ServicePlatformSettleStart.Trace lsr m irq t j i y)
    (p : ServicePlatformSettlePair.Pair m (ServicePlatformInitABI.back y) t i z u v n f g)

include tr p in
theorem token (peer : word m (BootPair.token (!i)) = if i then 0 else 0x113000) :
    (args (result i v)).m.mem (BootPair.token (!i)) = if i then 0 else 0x113000 := by
  rw [ServicePlatformSettleFrame.peer tr p]
  refine (ServiceDispatch.record (i := i) tr.reset.effect (!i) 0 (by decide)).trans ?_
  refine (tr.reset.ready.record (!i) 0 (by decide)).trans ?_
  rw [tr.reset.mem]
  exact peer

theorem exact (i : Bool) : (7 + Dispatch.ticks (if i then 0 else 0x113000) + 6) =
    if i then 21 else 22 := by cases i <;> decide

#print axioms token
#print axioms exact
end FormLang.Architecture.ServicePlatformSettleToken
