import FormLang.Architecture.ServiceResidentRelayFactor

namespace FormLang.Architecture.ServiceResidentWitnessElf.Relay
open Backend.X64
open ServicePilotWirePoll (Status)
open ServiceResidentWipe ServiceResidentBus
open Enroll (S machine)
open Done (State)
open Done.Bus (install memory merge)
open Enroll.Fabric (overlay)

/-- Equal CPU cuts agree on resident effects and written bytes even when
    the two schedules carry different device traffic. -/
theorem compare {ram c plan x ie st d f q r u v rs ks} (boot : Startup.Run ram c plan x)
    (a : execute x ie st d f q = some (u,rs)) (b : execute x ie st d f r = some (v,ks))
    (time : ticks q = ticks r) :
    Done.reads u = Done.reads v ∧ Done.cursor u = Done.cursor v ∧
    Done.Bus.sent u = Done.Bus.sent v ∧ latch u = latch v ∧
    Done.Bus.erased u = Done.Bus.erased v ∧ (Terminal u ↔ Terminal v) ∧
    (∀ i, Written i → memory u i = memory v i) ∧ ∀ m, install m u = install m v := by
  obtain ⟨s, left⟩ := cut boot a
  obtain ⟨t, right⟩ := cut boot b
  have path := left.path
  rw [time, right.path] at path
  obtain rfl := Option.some.inj path
  obtain ⟨ar, ac, asend, al, ae⟩ := left.effect
  obtain ⟨br, bc, bsend, bl, be⟩ := right.effect
  refine ⟨ar.trans br.symm, ac.trans bc.symm, asend.trans bsend.symm, al.trans bl.symm,
    ae.trans be.symm, left.done.trans right.done.symm,
    fun i h => (left.state.frame i h).trans (right.state.frame i h).symm, ?_⟩
  intro m
  rw [left.state.state, right.state.state, Done.Bus.twice, Done.Bus.twice]

#print axioms compare

end FormLang.Architecture.ServiceResidentWitnessElf.Relay
