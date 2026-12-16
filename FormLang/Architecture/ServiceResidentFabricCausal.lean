import FormLang.Architecture.ServiceResidentFabricCut
import FormLang.Architecture.ServiceResidentEnrollStable

namespace FormLang.Architecture.ServiceResidentWitnessElf.Enroll.Fabric
open Backend.X64
open ServicePilotWirePoll (Status)
open ServiceResidentWipe ServiceResidentBus
open BootByteWalk (Bytes)
open Nonce.Shared (backing fill blend)

/-- Only the CPU pulse count and the ordered event list matter, even on failure. -/
theorem schedule {ram cpu plan x} (boot : Startup.Run ram cpu plan x) (ie : Bool)
    (st d : Status) {q r : List Pulse} (time : ticks q = ticks r) (order : events q = events r) :
    execute x ie st d q = execute x ie st d r := by
  rw [Fabric.factor boot, Fabric.factor boot, time]
  unfold Nonce.Shared.traffic
  rw [order]

/-- Installing the event result preserves the CPU observations at this cut. -/
theorem Cut.pending {ram x ie st d q u rs v} (c : Cut ram x ie st d q u rs v) :
    reads u = reads v ∧ cursor u = cursor v ∧ u.sent = v.sent ∧
    latch u = latch v ∧ erased u = erased v := by
  rw [c.state]
  exact (effect (Nonce.Shared.traffic x q).1 v).2

/-- At any successful mixed cut, unread inputs cannot affect the state or replies. -/
theorem causal {ram cpu plan x ie st d q u rs} (boot : Startup.Run ram cpu plan x)
    (ok : execute x ie st d q = some (u,rs)) (alt data : Status)
    (hs : ∀ i, i < reads u → alt i = st i) (hd : ∀ i, i < cursor u → data i = d i) :
    execute x ie alt data q = some (u,rs) := by
  obtain ⟨v,c⟩ := cut boot ok
  have obs := c.pending
  rw [obs.1] at hs
  rw [obs.2.1] at hd
  have path : launch x ie alt data (ticks q) = some v :=
    (Enroll.stable c.path).2.2 alt data hs hd
  rw [← ok, Fabric.factor boot, Fabric.factor boot, path, c.path]

#print axioms schedule
#print axioms Cut.pending
#print axioms causal
end FormLang.Architecture.ServiceResidentWitnessElf.Enroll.Fabric
