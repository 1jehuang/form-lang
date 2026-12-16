import FormLang.Architecture.ServiceResidentFrontView
import FormLang.Architecture.ServiceResidentBusProgress

namespace FormLang.Architecture.ServiceResidentWitnessElf.Nonce.Shared
open ServiceResidentWipe ServiceResidentBus
open ServicePilotLiveDecode (bytes)

/-- The next sequential scrub step agrees at any reached refusal prefix. -/
theorem wipe_step {w ie u} (a : Wiping w ie u) {m : BootByteWalk.Bytes}
    (h : Stable (bytes w) m) :
    Scrub.step (Scrub.ram m) (Scrub.live m) u =
      Scrub.step (Scrub.ram (bytes w)) (Scrub.live (bytes w)) u := by
  obtain ⟨j, prefixRun⟩ := a.part
  change cpu w 0x1003da ie faithful (bytes w) j = some u at prefixRun
  have now := (h.cpu_eq a.map ie faithful j).trans prefixRun
  exact (ServiceResidentBus.next now).symm.trans
    ((h.cpu_eq a.map ie faithful (j+1)).trans (ServiceResidentBus.next prefixRun))

#print axioms wipe_step
end FormLang.Architecture.ServiceResidentWitnessElf.Nonce.Shared
