import FormLang.Architecture.ServiceResidentCustodyPosition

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

theorem exact_rx {d : Status} {limit rx rest t}
    (same : Conform.Agrees d 0 limit (rx ++ rest)) (size : t = rx.length) (le : t ≤ limit) :
    Raw.window d 0 t = rx := by
  refine Conform.exact_input ?_ size
  intro k hk hl
  have h := same k (by simp; omega) (Nat.lt_of_lt_of_le hl le)
  rwa [List.getElem?_append_left hk] at h

theorem published (rows : List Row) (xs : List Leg) :
    (Fence.published rows xs).map Row.entry = Bootstrap.log rows xs := by
  simp [Fence.published, Bootstrap.log, Roundtrip.records, List.map_flatMap]
  rfl

#print axioms exact_rx
#print axioms published

end FormLang.Architecture.ServiceResidentWitnessElf.Custody
