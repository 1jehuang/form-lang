import FormLang.Architecture.ServicePlatformVoluntaryPeer
import FormLang.Architecture.ServicePlatformExitRun

namespace FormLang.Architecture.ServicePlatformVoluntaryFinish
open Backend.X64 BootByteWalk

theorem fetch {q o} (eq : ServicePlatformVoluntaryPeer.Same q o) :
    ServicePlatformRejoinFetch.fetch q = ServicePlatformRejoinFetch.fetch o := by
  simp only [ServicePlatformRejoinFetch.fetch, eq.user, eq.root, eq.ram]

theorem finish {q o} (eq : ServicePlatformVoluntaryPeer.Same q o)
    (op : Guest.Shim.Op) (n : Nat) (b : Bytes) (gf : Nat → Nat) (fuel : Nat) :
    ServicePlatformExitRun.finish q op n b gf fuel =
      ServicePlatformExitRun.finish o op n b gf fuel := by
  have warm : ServicePlatformShimWarm.userAt .a q b = ServicePlatformShimWarm.userAt .a o b := by
    simp only [ServicePlatformShimWarm.userAt, ServicePlatformShimWarm.user, eq.user]
  simp only [ServicePlatformExitRun.finish, ServicePlatformShimStep.finish,
    ServicePlatformShimStep.finishJob, ServicePlatformShimStep.beginJob, eq.user, eq.root, warm]

#print axioms fetch
#print axioms finish
end FormLang.Architecture.ServicePlatformVoluntaryFinish
