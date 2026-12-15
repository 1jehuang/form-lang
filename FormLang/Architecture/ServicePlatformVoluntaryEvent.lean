import FormLang.Architecture.ServicePlatformVoluntaryPeer
import FormLang.Architecture.ServicePlatformVoluntaryInput

namespace FormLang.Architecture.ServicePlatformVoluntaryEvent
open ServicePlatformFirstResume (Output)
open ServicePlatformIntRun (runAt deliverAt Event)

variable {q o : Output} (eq : ServicePlatformVoluntaryPeer.Same q o)
include eq

theorem deliver (i : Bool) (gf : Nat → Nat) : runAt i q gf = runAt i o gf := by
  simp only [runAt, ServicePlatformUserFetch.fetch, deliverAt, eq.root, eq.user, eq.ram]

theorem cpu (i : Bool) (e : Event) :
    ServicePlatformVoluntaryInput.cpu i q e = ServicePlatformVoluntaryInput.cpu i o e := by
  simp only [ServicePlatformVoluntaryInput.cpu, ServicePlatformYieldCache.projectAt,
    ServicePlatformFirstData.replace, Event.kernel, BootGate.project, eq.cf, eq.zf]

#print axioms deliver
#print axioms cpu
end FormLang.Architecture.ServicePlatformVoluntaryEvent
