import FormLang.Architecture.ServiceResidentRelayFactor
import FormLang.Architecture.ServiceResidentRelayFuture

namespace FormLang.Architecture.ServiceResidentWitnessElf.Relay
open Backend.X64
open ServicePilotWirePoll (Status)
open ServiceResidentWipe ServiceResidentBus
open Enroll (S machine)
open Done (State)
open Done.Bus (install memory merge)
open Enroll.Fabric (overlay)

/-- Replay a successful prefix with identical consumed inputs and IRQs through the cut. -/
theorem causal {ram c plan x ie st d f q u rs} (boot : Startup.Run ram c plan x)
    (r : execute x ie st d f q = some (u,rs)) (alt data : Status) (g : Mask.Supply)
    (A : ∀ i, i < Done.reads u → alt i = st i) (B : ∀ i, i < Done.cursor u → data i = d i)
    (C : ∀ i, i ≤ Done.reads u → g i = f i) :
    execute x ie alt data g q = some (u,rs) := by
  obtain ⟨v,h⟩ := cut boot r
  rw [h.effect.1] at A C
  rw [h.effect.2.1] at B
  have replay : launch x ie alt data g (ticks q) = some v :=
    (stable h.path).2.2 alt data g A B C
  rw [← r, factor boot, factor boot, replay, h.path]

/-- Event placement relative to CPU ticks does not affect even a blocked execution. -/
theorem schedule {ram c plan x} (boot : Startup.Run ram c plan x) (ie : Bool)
    (st d : Status) (f : Mask.Supply) {q r : List Pulse}
    (time : ticks q = ticks r) (order : events q = events r) :
    execute x ie st d f q = execute x ie st d f r := by
  rw [factor boot, factor boot, time]
  unfold Nonce.Shared.traffic
  rw [order]

#print axioms causal
#print axioms schedule
end FormLang.Architecture.ServiceResidentWitnessElf.Relay
