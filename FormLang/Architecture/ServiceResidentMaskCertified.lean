import FormLang.Architecture.ServiceResidentMaskFrame
import FormLang.Architecture.ServiceResidentBus
import FormLang.Architecture.ServiceResidentTerminal

namespace FormLang.Architecture.ServiceResidentWitnessElf.Mask
open Backend.X64 Sys.KResident
open ServicePilotWirePoll (Status)
open Enroll (S Core machine point)
open ServiceResidentWipe

/-- Refusal cleanup at the projected return address uses the post-mask memory. -/
theorem shutdown {ram x h} {s v : S} (a : Enroll.Installed ram x h s)
    (m : Keeps s.base v.base) (zero : v.ax = 0) :
    ServiceResidentBus.Certified (machine v) 0x1003da false 20523 := by
  apply ServiceResidentBus.certify
  refine ⟨Scrub.ret_link (w := machine v) (clean := false) ?_ zero, ?_⟩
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

#print axioms shutdown
end FormLang.Architecture.ServiceResidentWitnessElf.Mask
