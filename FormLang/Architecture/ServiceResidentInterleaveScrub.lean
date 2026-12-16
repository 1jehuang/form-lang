import FormLang.Architecture.ServiceResidentInterleavePhase

namespace FormLang.Architecture.ServiceResidentWitnessElf.Done.Bus
open Backend.X64
open ServicePilotWirePoll (Status)
open ServiceResidentWipe ServiceResidentBus
open BootByteWalk (Bytes)
open Nonce.Shared (backing fill blend)
open Enroll (S Core machine point)
open Enroll.Fabric (overlay)

open ServicePilotLiveDecode (bytes)

variable {w ie u}

/-- Memory under a scrub may be updated by any checked device history.
The same proof applies to the short and full replies, even after OUT. -/
theorem Clearing.step (a : Clearing w ie u) {m : Bytes} (h : Stable (bytes w) m) :
    Scrub.step (Scrub.ram m) (Scrub.live m) u =
      Scrub.step (Scrub.ram (bytes w)) (Scrub.live (bytes w)) u := by
  obtain ⟨k,p⟩ := a.part
  obtain ⟨_,mapped⟩ := a.mapped
  change cpu w 0x1003da ie faithful (bytes w) k = some u at p
  have now := (h.cpu_eq mapped ie faithful k).trans p
  exact (ServiceResidentBus.next now).symm.trans
    ((h.cpu_eq mapped ie faithful (k+1)).trans (ServiceResidentBus.next p))

theorem Clearing.full (a : Clearing w ie u) (endOf : u.out ≠ none) :
    Scrub.ram (bytes w) u.stores = wipe resident (bytes w) := by
  obtain ⟨k,p⟩ := a.part
  obtain ⟨_,mapped⟩ := a.mapped
  have run := mapped.steps ie
  rw [((run.exact k u endOf).mp p).2]
  exact run.cleared.1

#print axioms Clearing.step
#print axioms Clearing.full

end FormLang.Architecture.ServiceResidentWitnessElf.Done.Bus
