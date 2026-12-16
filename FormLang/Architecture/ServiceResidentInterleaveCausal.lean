import FormLang.Architecture.ServiceResidentInterleaveFactor

namespace FormLang.Architecture.ServiceResidentWitnessElf.Done.Bus
open Backend.X64
open ServicePilotWirePoll (Status)
open ServiceResidentWipe ServiceResidentBus
open BootByteWalk (Bytes)
open Nonce.Shared (backing fill blend)
open Enroll (S Core machine point)
open Enroll.Fabric (overlay)

/-- Only the CPU pulse count and the ordered event list matter, even on failure. -/
theorem schedule {ram cpu plan x} (boot : Startup.Run ram cpu plan x) (ie : Bool)
    (st d : Status) (f : Mask.Supply) {q r : List Pulse} (time : ticks q = ticks r) (order : events q = events r) :
    execute x ie st d f q = execute x ie st d f r := by
  rw [Bus.factor boot, Bus.factor boot, time]
  unfold Nonce.Shared.traffic
  rw [order]

/-- At any successful mixed cut, unread inputs cannot affect the state or replies. -/
theorem causal {ram cpu plan x ie st d f q u rs} (boot : Startup.Run ram cpu plan x)
    (ok : execute x ie st d f q = some (u,rs)) (alt data : Status) (g : Mask.Supply)
    (hs : ∀ i, i < reads u → alt i = st i) (hd : ∀ i, i < cursor u → data i = d i)
    (hg : ∀ i, i ≤ reads u → g i = f i) :
    execute x ie alt data g q = some (u,rs) := by
  obtain ⟨v,c⟩ := cut boot ok
  have obs := c.pending
  rw [obs.1] at hs hg
  rw [obs.2.1] at hd
  have path : launch x ie alt data g (ticks q) = some v :=
    (Done.stable c.path).2.2 alt data g hs hd hg
  rw [← ok, Bus.factor boot, Bus.factor boot, path, c.path]

#print axioms schedule
#print axioms causal
end FormLang.Architecture.ServiceResidentWitnessElf.Done.Bus
