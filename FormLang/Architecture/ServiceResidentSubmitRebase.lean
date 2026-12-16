import FormLang.Architecture.ServiceResidentSubmitRetain
import FormLang.Architecture.ServiceResidentSubmitOpening
import FormLang.Architecture.ServiceResidentSubmitServed

namespace FormLang.Architecture.ServiceResidentWitnessElf.Submit
open Backend.X64
open ServicePilotWirePoll (Status)
open Sys.KResident hiding store
open Enroll (S Core machine point)
open ServiceResidentPacked (store write base place)
open ServiceResidentWipe ServiceResidentBus
open Enroll.Fabric (overlay)
open ServiceResident.Grant (offered Verified)
open Traffic (Walk receive)
open Sys.KResident.Review (Book)

/-- Complete the sweep and tail in the fixed 64-bit resident projection.
The final device history normalizes even the pre-argument state `y`.
This does not place later device writes earlier in the execution. -/
theorem Opening.complete {ram x h b bs st d s l y v m xs u n t j}
    (o : Opening ram x h b st d s l) (text : Text s.base.m.mem)
    (a : Loaded ram x h b st d s l y v) (verified : Verified h m xs u n (b::bs) t)
    (f : Controller.Inputs)
    (w : Traffic.Walk st 0 (Traffic.schedule h (b::bs)) j true (Traffic.schedule h (b::bs)))
    {mem : BootByteWalk.Bytes} (ready : ServiceResidentPages.Ready resident mem) :
    ∃ z k, Served ram x f h b bs t u n st j (overlay mem y) (overlay mem v) z k := by
  obtain ⟨y', v', other⟩ := (o.move ready).load (text.overlay (s := s) mem)
  obtain ⟨rfl, rfl⟩ := a.overlay other
  exact other.served o.valid verified f w

#print axioms Opening.complete

end FormLang.Architecture.ServiceResidentWitnessElf.Submit
