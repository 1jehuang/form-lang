import FormLang.Architecture.ServiceResidentResponsiveSelect

namespace FormLang.Architecture.ServiceResidentWitnessElf.Responsive
open Backend.X64
open ServicePilotWirePoll (Status)
open Enroll (S machine)
open Sys.KResident (Header Batch Entry)
open Circulate (Row End invoice)
open Roundtrip (Port Turn Session Safe Final Leg Result)
open ServiceResidentBus (Pulse ticks)
open Bootstrap (Source log Endpoint Released)

open ServiceResidentWipe
/-- Projected ticks for the original CALL and its first invoice. -/
theorem initial_bill {ram x ie st d irq q v h b s j y f rows out xs dst cap}
    (w : Window st cap) (r : Bootstrap.Run ram x ie st d irq q v h b s j y f rows out xs dst) :
    ticks q + invoice rows out ≤ 43504555506 + pickLimit cap := by
  obtain ⟨k,t,a,eq,time⟩ := r.src.origin
  obtain ⟨p,n,start,_,dec,cost⟩ := a.source
  have live : t.pc ≠ 0x1003da := by rw [a.pc]; decide
  cases dec with
  | refused _ _ e => exact False.elim (live e.pc)
  | stop _ _ e _ => exact False.elim (live e.toEnd.pc)
  | search pick _ _ _ =>
    rw [Relay.count] at cost
    rw [time, cost, eq]
    have mask := chosen w pick
    have enroll := start.maximum
    have packet := r.first.budget.2.2.2
    rw [eq] at packet
    omega

#print axioms initial_bill

end FormLang.Architecture.ServiceResidentWitnessElf.Responsive
