import FormLang.Architecture.ServiceResidentRelayFactor

namespace FormLang.Architecture.ServiceResidentWitnessElf.Relay
open Backend.X64
open ServicePilotWirePoll (Status)
open ServiceResidentWipe ServiceResidentBus
open Enroll (S machine)
open Done (State)
open Done.Bus (install memory merge)
open Enroll.Fabric (overlay)

/-- A mixed prefix preserves both the projected state and the device replies. -/
theorem before {ram c plan x ie st d f q u rs} (boot : Startup.Run ram c plan x)
    (run : Done.Bus.execute x ie st d f q = some (u,rs)) :
    execute x ie st d f q = some (u,rs) ∧ (Terminal u → Done.Terminal u) := by
  rw [Done.Bus.factor boot] at run
  obtain ⟨v,path,eq⟩ := Option.map_eq_some_iff.mp run
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
  constructor
  · rw [factor boot, initial boot path]; rfl
  intro halt
  apply (Done.Bus.terminal _ v).mpr
  have stop := (terminal _ v).mp halt
  cases Done.Bus.reached boot path with
  | before | scrub => exact stop
  | @active _ _ _ _ t a p live _ =>
    change t.pc = 0x11ec40 at stop
    rcases Done.Bus.covered a p with exit | mask | tx | park
    · exact exit.resolve_left live
    · have hi := mask.hi
      omega
    · have code := tx.code
      unfold Done.Site at code
      omega
    · rw [park.pc] at stop; contradiction

/-- Forever quiet probes leave every finite mixed prefix nonterminal. -/
theorem forever {ram c plan x ie st d f h s} (boot : Startup.Run ram c plan x)
    (a : Enroll.Started ram x st d h s) (p : Mask.Forever st d f s) :
    ∀ q, ∃ u rs, execute x ie st d f q = some (u,rs) ∧ ¬Terminal u := by
  intro q
  obtain ⟨u,rs,run,live⟩ := Done.Bus.forever (ie := ie) boot a p q
  obtain ⟨lifted,reflect⟩ := before boot run
  exact ⟨u,rs,lifted,mt reflect live⟩

#print axioms before
#print axioms forever

end FormLang.Architecture.ServiceResidentWitnessElf.Relay
