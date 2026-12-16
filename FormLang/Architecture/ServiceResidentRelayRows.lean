import FormLang.Architecture.ServiceResidentRelayFactor

namespace FormLang.Architecture.ServiceResidentWitnessElf.Relay
open Backend.X64
open ServicePilotWirePoll (Status)
open ServiceResidentWipe ServiceResidentBus
open Enroll (S machine)
open Done (State)
open Done.Bus (install memory merge)
open Enroll.Fabric (overlay)

/-- In the fixed 64-bit resident projection, removing the intake split preserves
both the active state and the ordered device replies at every defined cut. -/
theorem submitted {ram c plan x ie st d f q r u rs} (boot : Startup.Run ram c plan x)
    (path : Submit.execute x ie st d f q r = some (u, rs)) :
    execute x ie st d f (q ++ r) = some (.active u, rs) := by
  obtain ⟨_, _, front, pc⟩ := Submit.launched path
  obtain ⟨s, start, entry, _⟩ := Submit.origin boot front pc
  obtain ⟨_, dispatch⟩ := Submit.route_at boot start entry
  have segment : ∃ k t, Submit.Segment ram x ie st d f q k s t := by
    rcases dispatch.route with ⟨_, _, _, _, _, _, seg⟩ | ⟨_, _, _, _, seg⟩
    · exact ⟨_, _, seg⟩
    · exact ⟨_, _, seg⟩
  obtain ⟨_, _, seg⟩ := segment
  obtain ⟨v, trail, _, result, _⟩ := seg.partialRun r ((seg.accepted r).mp (by rw [path]; simp))
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (result.symm.trans path))
  have pre := initial boot start
  rw [factor boot, ticks_append]
  unfold launch at pre ⊢
  rw [cpu_add, pre, Option.bind_some, intake trail]
  rfl

#print axioms submitted

end FormLang.Architecture.ServiceResidentWitnessElf.Relay
