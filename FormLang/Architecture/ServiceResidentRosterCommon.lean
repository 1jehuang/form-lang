import FormLang.Architecture.ServiceResidentRosterCuts

namespace FormLang.Architecture.ServiceResident.Grant.Restart.Roster
open Sys.KResident Sys.KResident.Review
open Sys.KResident.Rate (Snapshot)
open Backend.X64 ServiceResidentWitnessElf
open ServicePilotWirePoll (Status)

theorem Shared.unique {log rows more} (ok : Shared Full log rows)
    (other : Shared Full log more) : rows = more := by
  induction ok generalizing more with
  | nil => cases other; rfl
  | cons one _ ih =>
    cases other with
    | cons two rest =>
      rw [ih rest]
      cases one with
      | gap => cases two; rfl
      | boot forecast _ =>
        cases two with
        | boot prediction _ =>
          cases Option.some.inj (forecast.symm.trans prediction)
          rfl

theorem Shared.actual {log rows} (ok : Shared Full log rows)
    (ram : BootByteWalk.Bytes) (cpu : XSt) (plan : ServicePilotProbeBoot.Plan)
    (ie : Bool) (tail : Status) (irq : Mask.Supply) (f : Controller.Inputs) :
    Shared Cut log rows := by
  induction ok with
  | nil => exact .nil
  | cons one _ ih =>
    refine .cons ?_ ih
    cases one with
    | gap p g => exact .gap p g
    | boot _ run =>
      rcases run with stopped | complete
      · rw [stopped.2.1]
        exact .stop _ stopped.1
      · obtain ⟨c, live, _, _, _, _, _, _, _, logEq, _⟩ := complete ram cpu plan ie tail irq f
        simpa only [List.take_length, logEq] using Cut.live live c.log.length

#print axioms Shared.unique
#print axioms Shared.actual
end FormLang.Architecture.ServiceResident.Grant.Restart.Roster
