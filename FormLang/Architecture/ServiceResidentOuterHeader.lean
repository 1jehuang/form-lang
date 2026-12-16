import FormLang.Architecture.ServiceResidentOuterDefs
import FormLang.Architecture.ServiceResidentFabricObserve

namespace FormLang.Architecture.ServiceResidentWitnessElf.Outer
open Backend.X64 (XSt)
open ServiceResidentDma (reserved)
open ServicePilotLiveDecode (bytes)
open BootByteWalk (Bytes)

/-- The reached header machine retains the device-only exterior and reply stream. -/
theorem header {ram x ie st d q r rs v}
    (c : Enroll.Fabric.Cut ram x ie st d q (.header r) rs v) :
    Hardware.ServiceDma.AgreeOutside reserved (bytes (Enroll.machine r))
      (Hardware.ServiceDma.run (ServiceResidentDma.requests (ServiceResidentBus.events q)) ram).1 ∧
    rs = (Hardware.ServiceDma.run (ServiceResidentDma.requests (ServiceResidentBus.events q)) ram).2 := by
  have sep := c.observe.2.2
  exact ⟨sep.outside, sep.replies⟩

#print axioms header

end FormLang.Architecture.ServiceResidentWitnessElf.Outer
