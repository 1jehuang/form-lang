import FormLang.Architecture.ServiceResidentRosterCuts

namespace FormLang.Architecture.ServiceResident.Grant.Restart.Roster
open Sys.KResident Sys.KResident.Review
open Sys.KResident.Rate (Snapshot)
open ServiceResidentWitnessElf

theorem observed {log rows} (ok : Shared Cut log rows) (p : Nat) :
    Custody.Observed (parts p log) (history p log rows) := by
  induction ok with
  | nil => exact .nil
  | cons one _ ih =>
    cases one with
    | gap q g =>
      by_cases h : p = q
      · simpa [parts, history, pick, select, h] using Custody.Observed.gap g ih
      · simpa [parts, history, pick, select, h] using ih
    | stop b empty =>
      cases h : b.index p with
      | none => simpa [parts, history, pick, select, h] using ih
      | some i =>
        simpa [parts, history, pick, select, h, owned] using
          Custody.Observed.empty (b.visit i) empty ih
    | @live b c r k =>
      cases h : b.index p with
      | none => simpa [parts, history, pick, select, h] using ih
      | some i =>
        simpa [parts, history, pick, select, h, Boot.visit] using
          Custody.Observed.boot (Roster.relabel r i) k ih

#print axioms observed
end FormLang.Architecture.ServiceResident.Grant.Restart.Roster
