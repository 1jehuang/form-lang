import FormLang.Architecture.ServiceResidentMaskFates
import FormLang.Architecture.ServiceResidentMaskLive
import FormLang.Architecture.ServiceResidentEnrollComplete

namespace FormLang.Architecture.ServiceResidentWitnessElf.Mask
open Backend.X64 Sys.KResident
open ServicePilotWirePoll (Status)
open Enroll (S Core machine point)
open ServiceResidentWipe

variable {st d : Status} {f : Supply} {s t : S} {x : XSt} {n : Nat}

/-- The selected machine retains the loop obligations without reinstalling the controller. -/
theorem Selected.prepared {ram h} (v : Selected d s t) (a : Enroll.Installed ram x h s)
    (p : Path st d f n s t) : Enroll.Prepared ram x h t := by
  obtain ⟨ready, ring, zero, saved, clean⟩ := live a p.keep v.stack
  refine ⟨ready, ring, zero, saved, Scrub.Text.move a.safe.1 ?_, clean⟩
  intro addr site
  unfold Scrub.Site at site
  exact p.keep addr (by unfold Away; omega)

/-- Continue from the selected state in the fixed 64-bit resident projection. -/
theorem Selected.complete {ram h m xs u book bs tr j} (v : Selected d s t)
    (a : Enroll.Installed ram x h s) (p : Path st d f n s t)
    (verified : ServiceResident.Grant.Verified h m xs u book bs tr) (inputs : Controller.Inputs)
    (w : Traffic.Walk st 0 (Traffic.schedule h bs) j true (Traffic.schedule h bs)) :
    ∃ rs y k, Enroll.Complete ram x inputs h bs tr u book st j t rs y k :=
  (v.prepared a p).complete verified inputs w

#print axioms Selected.prepared
#print axioms Selected.complete

end FormLang.Architecture.ServiceResidentWitnessElf.Mask
