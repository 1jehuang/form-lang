import FormLang.Architecture.ServiceResidentResponsiveInput

namespace FormLang.Architecture.ServiceResidentWitnessElf.Responsive
open Backend.X64
open ServicePilotWirePoll (Status)
open Enroll (S machine)
open Sys.KResident (Header Batch Entry)
open Circulate (Row End invoice)
open Roundtrip (Port Turn Session Safe Final Leg Result)
open ServiceResidentBus (Pulse ticks)
open Bootstrap (Source Run log Endpoint Released)

theorem route {ram cpu plan x ie st d irq n cap} {s : S}
    (boot : Startup.Run ram cpu plan x) (atPc : s.pc = 0x11e4c0)
    (r : Done.launch x ie st d irq n = some (.active s))
    (bound : n ≤ 2288003416 + pickLimit cap) :
    ∃ k t, Relay.End ram x ie st d irq k t ∧ k ≤ initialLimit cap := by
  obtain ⟨_,start⟩ := Submit.route_at (q := List.replicate n .cpu) boot
    (by rw [Relay.count]; exact r) atPc
  unfold initialLimit
  rcases start.route with ⟨_,_,_,_,o,load,_⟩ | ⟨_,_,_,bad,_⟩
  · refine ⟨_,_,.probe start o load,?_⟩
    have upper := (load.charge o.valid).2.1
    omega
  · exact ⟨_,_,.reject start bad, Nat.add_le_add_right (Nat.add_le_add bound bad.ticks) _⟩

#print axioms route

end FormLang.Architecture.ServiceResidentWitnessElf.Responsive
