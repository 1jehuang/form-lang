import FormLang.Architecture.ServiceResidentOuterHeader
import FormLang.Architecture.ServiceResidentOuterTrace
import FormLang.Architecture.ServiceResidentFabricPaid

namespace FormLang.Architecture.ServiceResidentWitnessElf.Outer
open Backend.X64 (XSt)
open ServiceResidentDma (reserved)
open ServicePilotLiveDecode (bytes)
open BootByteWalk (Bytes)

/-- Every executed enrollment prefix preserves the exterior and ordered replies. -/
theorem atPrefix {ram x ie st d q u rs} (contract : Enroll.Fabric.Contract ram x)
    (run : Enroll.Fabric.execute x ie st d q = some (u,rs)) :
    Trace ram (ServiceResidentBus.events q) (Enroll.Fabric.memory u) rs := by
  obtain ⟨_, c⟩ := contract.everyCut run
  have sep := c.observe.2.2
  exact ⟨sep.outside, sep.replies⟩

/-- The billed header transition and device trace refer to the same reached state. -/
theorem observed {ram x f st d j h bs t u n v ie q s out}
    (contract : Enroll.Fabric.Contract ram x)
    (a : Enroll.Fabric.Paid ram x f st d j h bs t u n v)
    (r : Enroll.Fabric.execute x ie st d q = some (.header s,out)) (pc : s.pc = 0x11e428) :
    ServiceResidentBus.ticks q = Enroll.price s.reads h ∧
    Trace ram (ServiceResidentBus.events q) (bytes (Enroll.machine s)) out ∧
    Enroll.Installed ram x h s ∧
    ∃ rs y k, Enroll.Complete ram x f h bs t u n st j s rs y k := by
  obtain ⟨_, c⟩ := contract.everyCut r
  obtain ⟨time, installed⟩ := a.observed r pc
  exact ⟨time, header c, installed⟩

#print axioms atPrefix
#print axioms observed

end FormLang.Architecture.ServiceResidentWitnessElf.Outer
