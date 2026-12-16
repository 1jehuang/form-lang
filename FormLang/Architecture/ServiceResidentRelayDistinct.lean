import FormLang.Architecture.ServiceResidentRelayLimit
import FormLang.Architecture.ServiceResidentRelayCompare
import FormLang.Architecture.ServiceResidentRelayWipe

namespace FormLang.Architecture.ServiceResidentWitnessElf.Relay
open Backend.X64
open ServicePilotWirePoll (Status)
open ServiceResidentWipe ServiceResidentBus
open Enroll (S machine)
open Done (State)
open Done.Bus (install memory merge)
open Enroll.Fabric (overlay)

/-- In the fixed 64-bit resident projection, terminal schedules agree on the
CPU tick and endpoint observations, even when their device replies differ. -/
theorem distinct {ram c plan x ie st d f q r u v rs ks} (boot : Startup.Run ram c plan x)
    (a : execute x ie st d f q = some (u,rs)) (b : execute x ie st d f r = some (v,ks))
    (s : Terminal u) (t : Terminal v) :
    ticks q = ticks r ∧ Done.Bus.output x u = Done.Bus.output x v ∧
    (∀ i, Written i → memory u i = memory v i) ∧ ∀ m, install m u = install m v := by
  obtain ⟨_, left⟩ := cut boot a
  have bound := limit boot left.path (left.done.mp s)
  have time := ((bound.first r).mp ⟨v, ks, b, t⟩).symm
  obtain ⟨_, _, _, _, _, _, frame, same⟩ := compare boot a b time
  refine ⟨time, ?_, frame, same⟩
  have out := congrArg (Done.Bus.output x) (same ram)
  rwa [Done.Bus.output_install, Done.Bus.output_install] at out

#print axioms distinct

end FormLang.Architecture.ServiceResidentWitnessElf.Relay
