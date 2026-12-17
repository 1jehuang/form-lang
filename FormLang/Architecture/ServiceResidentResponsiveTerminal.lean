import FormLang.Architecture.ServiceResidentResponsiveStall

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

theorem session_exit {ram x h f st d irq p xs dst} (a : ResponsiveInput st irq)
    (r : Session ram x h f st d irq p xs dst) (stop : Final dst) :
    ∃ ok t z, dst = .exit ok t z := by
  induction r with
  | nil => exact False.elim stop
  | more _ _ _ ih => exact ih stop
  | last _ turn _ =>
    cases turn with
    | @quiet _ s _ idle =>
      obtain ⟨n,no⟩ := a.eventual s.reads
      exact False.elim (no (idle.quiet n))
    | parked sent miss =>
      cases sent with
      | sent outcome => exact False.elim (awake a (outcome.success rfl) miss)
    | served _ _ arrival =>
      cases arrival with
      | drained => exact False.elim stop
      | exhausted | refused => exact ⟨_,_,_,rfl⟩
    | broken | stop | declined => exact ⟨_,_,_,rfl⟩

theorem exited {ram x ie st d irq q v h b s j y f rows out xs dst} (a : ResponsiveInput st irq)
    (r : Bootstrap.Run ram x ie st d irq q v h b s j y f rows out xs dst) (stop : Final dst) :
    ∃ ok t z, dst = .exit ok t z ∧ Roundtrip.Erased ok t z := by
  have safe := r.safe
  cases r.rest with
  | drained _ _ later =>
    obtain ⟨ok,t,z,rfl⟩ := session_exit a later stop
    exact ⟨ok,t,z,rfl,safe⟩
  | refused => exact ⟨_,_,_,rfl,safe⟩

#print axioms session_exit
#print axioms exited

end FormLang.Architecture.ServiceResidentWitnessElf.Responsive
