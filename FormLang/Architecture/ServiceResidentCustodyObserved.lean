import FormLang.Architecture.ServiceResidentCustodySupply

namespace FormLang.Architecture.ServiceResidentWitnessElf.Custody
open Backend.X64
open ServicePilotWirePoll (Status)
open Sys.KResident
open Sys.KResident.Review (Book Exchange Approved start? start_iff view)
open Sys.KResident.Rate (Snapshot Record)
open Sys.KServiceRecovery (Job)
open ServiceResident
open ServiceResident.Grant (Verified offered)
open ServiceResident.Grant.Restart (Part Visit Lost Linked Audit replay Charged)
open ServiceResidentBus (Pulse ticks)
open Circulate (Row End)
open Roundtrip (Leg Result)

theorem Supplied.observed {ps es} (s : Supplied ps es) (ram : BootByteWalk.Bytes) (cpu : XSt)
    (plan : ServicePilotProbeBoot.Plan) (ie : Bool) (tail : Status) (irq : Mask.Supply)
    (f : Controller.Inputs) : Observed ps es := by
  induction s with
  | nil => exact .nil
  | gap g _ ih => exact .gap g ih
  | boot _ run _ ih =>
    rcases run with stop | full
    · rw [stop.2.1]
      exact .empty _ stop.1 ih
    · exact full.observe ih ram cpu plan ie tail irq f

theorem Supplied.charged {ps es} (s : Supplied ps es) : Charged ps es := by
  induction s with
  | nil => exact .nil
  | gap g _ ih => exact .gap g ih
  | @boot b tape ps es cast _ _ ih =>
    obtain ⟨_, _, _, _, _, session⟩ := Stream.predict?_iff.mp cast
    rw [← Grant.issued session]
    exact .boot ⟨tape, [], cast, (List.append_nil _).symm⟩ ih

#print axioms Supplied.observed
#print axioms Supplied.charged

end FormLang.Architecture.ServiceResidentWitnessElf.Custody
