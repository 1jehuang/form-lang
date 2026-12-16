import FormLang.Architecture.ServiceResidentInterleaveFactor
import FormLang.Architecture.ServiceResidentFabricInstall

namespace FormLang.Architecture.ServiceResidentWitnessElf.Done.Bus
open Backend.X64
open ServicePilotWirePoll (Status)
open ServiceResidentWipe ServiceResidentBus
open BootByteWalk (Bytes)
open Nonce.Shared (backing fill blend)
open Enroll (S Core machine point)
open Enroll.Fabric (overlay)

/-- In the fixed 64-bit resident projection, ready marked pages preserve
post-mask preparation without requiring an installed program counter. -/
theorem prepared_overlay {ram x h s m} (a : Enroll.Prepared ram x h s)
    (live : ServiceResidentPages.Ready resident m) : Enroll.Prepared ram x h (overlay m s) := by
  obtain ⟨ring,zero,saved⟩ := Enroll.Fabric.kept a.ring a.zero a.saved m
  exact ⟨Enroll.Fabric.live a.ready live,ring,zero,saved,Enroll.Fabric.prepared a.safe m⟩

#print axioms prepared_overlay

end FormLang.Architecture.ServiceResidentWitnessElf.Done.Bus
