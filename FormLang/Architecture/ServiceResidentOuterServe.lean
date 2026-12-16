import FormLang.Architecture.ServiceResidentOuterDefs
import FormLang.Architecture.ServiceResidentScrubInvoke
import FormLang.Architecture.ServiceResidentDelivery

namespace FormLang.Architecture.ServiceResidentWitnessElf.Outer
open Backend.X64 (XSt)
open ServiceResidentDma (reserved)
open ServicePilotLiveDecode (bytes)
open BootByteWalk (Bytes)

/-- Exterior words are preserved at each boundary of a resident delivery. -/
theorem delivered {ram f nonce n s t fs x e y k}
    (d : Controller.Delivery ram f nonce n s t fs x e y k) :
    Keeps x y ∧ Keeps y (ServiceResidentPacked.clear y e.frame.owner) ∧
    Keeps (ServiceResidentPacked.clear y e.frame.owner) (Controller.publish y e.frame.owner) := by
  refine ⟨?_, ?_, ?_⟩ <;> intro a off <;> unfold reserved at off
  · by_cases low : a < 0x100000
    · exact ServiceResidentWipe.Scrub.admitted d.path
        (d.before.pending.rows _ (.head _)).owner a (.inl (by omega))
    · exact d.post.slots a (by omega)
  · exact d.clearSlot.keep.frame a (by omega)
  · exact d.output.frame a (by omega)

#print axioms delivered

end FormLang.Architecture.ServiceResidentWitnessElf.Outer
