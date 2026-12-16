import FormLang.Architecture.ServiceResidentOuterDefs
import FormLang.Architecture.ServiceResidentExit
import FormLang.Architecture.ServiceResidentBusRegion

namespace FormLang.Architecture.ServiceResidentWitnessElf.Outer
open Backend.X64 (XSt)
open ServiceResidentDma (reserved)
open ServicePilotLiveDecode (bytes)
open BootByteWalk (Bytes)

theorem ret (y : XSt) (v : UInt8) :
    Keeps y (Return.afterRet (ServiceResident.returnState y v)) := fun _ _ => rfl

theorem refuse (y : XSt) : Keeps y (Return.afterRet (y.set 1 0)) := fun _ _ => rfl

theorem clean {x y : XSt} (a : Keeps x y) :
    Hardware.ServiceDma.AgreeOutside reserved (ServiceResidentWipe.wipe resident (bytes y)) (bytes x) := by
  intro p off
  have outside : ¬ ServiceResidentWipe.Written p := fun h => off (ServiceResidentBus.safe_write h).1
  rw [ServiceResidentWipe.exact Return.wipeCode, ite_eq_right outside]
  exact a.bytes p off

#print axioms ret
#print axioms refuse
#print axioms clean

end FormLang.Architecture.ServiceResidentWitnessElf.Outer
