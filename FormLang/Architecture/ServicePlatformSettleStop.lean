import FormLang.Architecture.ServicePlatformHandlerStop
import FormLang.Architecture.ServicePlatformSettleReload

namespace FormLang.Architecture.ServicePlatformSettleStop
open ServicePlatformSettleRun (run step)

theorem exact {lsr m n s t} (p : run lsr m n s = some t) (pc : t.pc = 0x100310)
    (j : Nat) : (∃ w, run lsr m j s = some w ∧ w.pc = 0x100310) ↔ j = n :=
  ServicePlatformHandlerStop.exactAt (step lsr m) 0x100310 (ServicePlatformSettleReload.stop lsr m)
    p pc j

#print axioms exact
end FormLang.Architecture.ServicePlatformSettleStop
