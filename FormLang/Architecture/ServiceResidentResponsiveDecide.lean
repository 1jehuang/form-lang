import FormLang.Architecture.ServiceResidentResponsiveArrival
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

theorem decide_at {ram cpu plan x st d irq h s n t} (boot : Startup.Run ram cpu plan x)
    (a : Enroll.Started ram x st d h s) (r : Done.Decision ram x h st d irq s n t)
    (ie : Bool) : ∃ k u, Frontier ram x ie st d irq k u := by
  have run := (r.final a ie).actual
  cases r with
  | refused reason bound ret =>
    exact ⟨_, _, returned boot a ret (fun _ w => refused w reason bound)⟩
  | stop choice walk reply _ =>
    exact ⟨_, _, returned boot a reply.toEnd (fun _ w => stop_bill w choice walk)⟩
  | search choice _ pc _ =>
    have ne : t.pc ≠ 0x1003da := by rw [pc]; decide
    rw [Done.finalState, ite_eq_right ne, Done.extra, ite_eq_right ne, Nat.add_zero] at run
    exact search boot pc run (fun _ w => Nat.add_le_add a.maximum (chosen w choice))

#print axioms decide_at

end FormLang.Architecture.ServiceResidentWitnessElf.Responsive
