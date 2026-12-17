import FormLang.Architecture.ServiceResidentCustodyWitness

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

/-- The empty cut leaves the entire forecast input as the suffix. -/
theorem silent {b : Visit} {a z} (ok : b.run a = some z) : b.received [] := by
  obtain ⟨_, _, _, _, start, _, approved, _⟩ := Grant.Restart.Visit.run_iff.mp ok
  obtain ⟨_, t, v⟩ := Grant.verify start approved
  refine ⟨t, t.input, ?_, rfl⟩
  rw [(start_iff.mp start).2.1, v.forecast]

theorem initial {b : Visit} {a z ps es} (ok : b.run a = some z) (tail : Charged ps es) :
    Charged (.boot b :: ps) es := by
  exact Charged.boot (silent ok) tail

#print axioms silent
#print axioms initial

end FormLang.Architecture.ServiceResidentWitnessElf.Custody
