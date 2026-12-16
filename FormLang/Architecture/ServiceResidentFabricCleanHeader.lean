import FormLang.Architecture.ServiceResidentFabricCompare

namespace FormLang.Architecture.ServiceResidentWitnessElf.Enroll.Fabric
open Backend.X64
open ServicePilotWirePoll (Status)
open ServiceResidentWipe ServiceResidentBus
open BootByteWalk (Bytes)
open Nonce.Shared (backing fill blend)

/-- At equal CPU ticks, changing unread inputs and device traffic preserves the resident projection. -/
theorem future {ram cpu plan x ie st d q u rs} (boot : Startup.Run ram cpu plan x)
    (ok : execute x ie st d q = some (u,rs)) (alt data : Status)
    (hs : ∀ i, i < reads u → alt i = st i) (hd : ∀ i, i < cursor u → data i = d i)
    {p : List Pulse} (time : ticks q = ticks p) :
    ∃ w, execute x ie alt data p = some (w,(Nonce.Shared.traffic x p).2) ∧
    (Done u ↔ Done w) ∧ reads u = reads w ∧ cursor u = cursor w ∧ u.sent = w.sent ∧
    latch u = latch w ∧ erased u = erased w ∧ ∀ k, Safe k → memory u k = memory w k := by
  have same := causal boot ok alt data hs hd
  obtain ⟨v,c⟩ := cut boot same
  have run : execute x ie alt data p =
      some (install (Nonce.Shared.traffic x p).1 v,(Nonce.Shared.traffic x p).2) := by
    rw [Fabric.factor boot, ← time, c.path]
    rfl
  exact ⟨_, run, compare boot same run time⟩

#print axioms future
end FormLang.Architecture.ServiceResidentWitnessElf.Enroll.Fabric
