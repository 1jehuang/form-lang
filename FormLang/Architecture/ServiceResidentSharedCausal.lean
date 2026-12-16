import FormLang.Architecture.ServiceResidentSharedCut

namespace FormLang.Architecture.ServiceResidentWitnessElf.Nonce.Shared
open ServiceResidentBus
open ServicePilotWirePoll (Status)

/-- Only the CPU pulse count and the ordered event list matter, even on failure. -/
theorem schedule {ram cpu plan x} (boot : Startup.Run ram cpu plan x) (ie : Bool)
    (st d : Status) {q r : List Pulse} (time : ticks q = ticks r) (order : events q = events r) :
    execute x ie st d q = execute x ie st d r := by
  rw [Shared.factor boot, Shared.factor boot, time]
  unfold traffic
  rw [order]

/-- At any successful mixed cut, unread inputs cannot affect the state or replies. -/
theorem causal {ram cpu plan x ie st d q u rs} (boot : Startup.Run ram cpu plan x)
    (ok : execute x ie st d q = some (u,rs)) (alt data : Status)
    (hs : ∀ i, i < reads u → alt i = st i) (hd : ∀ i, i < cursor u → data i = d i) :
    execute x ie alt data q = some (u,rs) := by
  obtain ⟨v,c⟩ := cut boot ok
  have obs := effect (traffic x q).1 v
  rw [c.state, obs.2.1] at hs
  rw [c.state, obs.2.2.1] at hd
  have path : launch x ie alt data (ticks q) = some v :=
    (Nonce.stable c.path).2.2 alt data hs hd
  rw [← ok, Shared.factor boot, Shared.factor boot, path, c.path]

#print axioms schedule
#print axioms causal
end FormLang.Architecture.ServiceResidentWitnessElf.Nonce.Shared
