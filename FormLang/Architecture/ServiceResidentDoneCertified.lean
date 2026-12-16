import FormLang.Architecture.ServiceResidentMaskCertified

namespace FormLang.Architecture.ServiceResidentWitnessElf.Done
open Backend.X64 Sys.KResident
open ServicePilotWirePoll (Status)
open Enroll (S Core machine point)
open ServiceResidentWipe Mask

/-- Cleanup for either result at the projected return address uses the post-mask memory. -/
theorem certified {ram x h} {s v : S} {ok : Bool} (a : Enroll.Installed ram x h s)
    (m : Mask.Keeps s.base v.base) (ax : v.ax = if ok then 1 else 0) :
    ServiceResidentBus.Certified (machine v) 0x1003da ok (ServiceResidentWipe.Scrub.cost ok) := by
  apply ServiceResidentBus.certify
  refine ⟨Scrub.ret_link (w := machine v) (clean := ok) ?_ ax, ?_⟩
  · apply Scrub.Text.move a.safe.1
    intro p site
    unfold Scrub.Site at site
    exact m p (by unfold Away; omega)
  · apply ready_frame (Controller.source_ready a.ready.ready.source)
    intro p off
    unfold Written Scanned at off
    change Prime.image v.base.m.mem p = Prime.image s.base.m.mem p
    unfold Prime.image
    rw [m _ (by unfold Away; omega)]

#print axioms certified
end FormLang.Architecture.ServiceResidentWitnessElf.Done
