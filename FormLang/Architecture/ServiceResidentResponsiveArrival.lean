import FormLang.Architecture.ServiceResidentResponsiveFront
import FormLang.Architecture.ServiceResidentResponsiveSearch

namespace FormLang.Architecture.ServiceResidentWitnessElf.Responsive
open Backend.X64
open ServicePilotWirePoll (Status)
open Enroll (S machine)
open Sys.KResident (Header Batch Entry)
open Circulate (Row End invoice)
open Roundtrip (Port Turn Session Safe Final Leg Result)
open ServiceResidentBus (Pulse ticks)
open Bootstrap (Source Run log Endpoint Released)
open ServiceResidentWipe

/-- Fix the first stop independently of whether any status window exists. -/
theorem search {ram cpu plan x ie st d irq n} {s : S}
    (boot : Startup.Run ram cpu plan x) (pc : s.pc = 0x11e4c0)
    (r : Done.launch x ie st d irq n = some (.active s))
    (bound : ∀ cap, Window st cap → n ≤ 2288003416 + pickLimit cap) :
    ∃ k t, Frontier ram x ie st d irq k t := by
  obtain ⟨k, t, path, _⟩ := route (cap := n) boot pc r (by unfold pickLimit; omega)
  have clock := Relay.completed boot path
  refine ⟨k, t, path, clock, ?_⟩
  intro cap w
  obtain ⟨_, _, other, bill⟩ := route boot pc r (bound cap w)
  rw [(sameFront clock (Relay.completed boot other)).1]
  exact bill

#print axioms search

end FormLang.Architecture.ServiceResidentWitnessElf.Responsive
