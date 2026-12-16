import FormLang.Architecture.ServiceResidentFabricReady
import FormLang.Architecture.ServiceResidentFabricFresh
import FormLang.Architecture.ServiceResidentFabricRing
import FormLang.Architecture.ServiceResidentFabricCut

namespace FormLang.Architecture.ServiceResidentWitnessElf.Enroll.Fabric
open Backend.X64
open ServicePilotWirePoll (Status)
open ServiceResidentWipe ServiceResidentBus
open BootByteWalk (Bytes)
open Nonce.Shared (backing fill blend)

/-- Page walks need not restore pristine entries. Readiness of the marked
image suffices for the actual backing, even with unrelated exterior RAM. -/
theorem live {ram nonce n s fs x m} (l : Controller.Live ram nonce n s fs x)
    (ok : ServiceResidentPages.Ready resident m) :
    Controller.Live ram nonce n s fs (backing m x) := by
  obtain ⟨bank,pending⟩ := rows l.held l.pending m
  exact ⟨l.sp,ready ok l.ready,bank,pending,
    (Nonce.Shared.fill_safe m x.m.mem 0x11b400 (by decide)).trans l.seq,
    (Nonce.Shared.fill_safe m x.m.mem 0x11b408 (by decide)).trans l.boot,fresh l.fresh m⟩

theorem installed {ram x h v m} (a : Installed ram x h v)
    (ok : ServiceResidentPages.Ready resident m) : Installed ram x h (overlay m v) := by
  obtain ⟨ring,zero,saved⟩ := kept a.ring a.zero a.saved m
  exact ⟨a.pc,a.ports,a.mask,live a.ready ok,ring,zero,saved,prepared a.safe m⟩

theorem traffic_ready {ram cpu plan x} (boot : Startup.Run ram cpu plan x) (q : List Pulse) :
    ServiceResidentPages.Ready resident (Nonce.Shared.traffic x q).1 :=
  (ServiceResidentDma.history (Prime.pages boot.armed (.refl _)) (events q)).1

#print axioms live
#print axioms installed
#print axioms traffic_ready

end FormLang.Architecture.ServiceResidentWitnessElf.Enroll.Fabric
