import FormLang.Architecture.ServiceResidentDonePrior
import FormLang.Architecture.ServiceResidentDoneExact

namespace FormLang.Architecture.ServiceResidentWitnessElf.Done
open Backend.X64 Sys.KResident
open ServicePilotWirePoll (Status)
open Enroll (S Core machine point)

/-- A wiped enrollment failure stays terminal at its original projected clock. -/
theorem early_stop {x st d j ops tag n t} (p : Enroll.Failure x st d j ops tag n t)
    (ie : Bool) (f : Mask.Supply) :
    launch x ie st d f n = some (.before t) ∧ Terminal (.before t) := by
  have stay : arrive t = .before t := by
    obtain ⟨w, clean, _⟩ := p.wipe
    cases t with
    | prior | refusal => rfl
    | header => simp [Enroll.State.cleaned] at clean
  refine ⟨?_, (p.clock ie).done⟩
  rw [← stay]
  exact before_run (p.clock ie).actual

/-- READY enters the drive without an extra projected step. -/
theorem opening {ram x st d h v} (a : Enroll.Started ram x st d h v)
    (ie : Bool) (f : Mask.Supply) :
    launch x ie st d f (Enroll.price v.reads h) = some (hand ie v) ∧ hand ie v = .active v := by
  have pc : v.pc = 0x11e428 := (a.clock ie).done
  have active : hand ie v = .active v := ite_eq_right (by rw [pc]; decide)
  refine ⟨?_, active⟩
  rw [active, ← show arrive (.header v) = .active v from ite_eq_left pc]
  exact before_run (a.clock ie).actual

#print axioms early_stop
#print axioms opening
end FormLang.Architecture.ServiceResidentWitnessElf.Done
