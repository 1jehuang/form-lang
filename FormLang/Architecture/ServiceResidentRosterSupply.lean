import FormLang.Architecture.ServiceResidentRosterCuts

namespace FormLang.Architecture.ServiceResident.Grant.Restart.Roster
open Sys.KResident Sys.KResident.Review
open Sys.KResident.Rate (Snapshot)
open ServiceResidentWitnessElf

theorem supplied {log rows} (ok : Shared Full log rows) (p : Nat) :
    Custody.Supplied (parts p log) (history p log rows) := by
  induction ok with
  | nil => exact .nil
  | cons one _ ih =>
    cases one with
    | gap q g =>
      by_cases h : p = q
      · simp only [parts, List.filterMap_cons, pick, ite_eq_left h]
        exact .gap g ih
      · simp only [parts, List.filterMap_cons, pick, ite_eq_right h]
        exact ih
    | @boot b tape forecast run =>
      cases h : b.index p with
      | none =>
        simp only [parts, List.filterMap_cons, pick, history, List.zipWith_cons_cons,
          List.flatten_cons, select, h, Option.map_none, List.nil_append]
        exact ih
      | some i =>
        simp only [parts, List.filterMap_cons, pick, history, List.zipWith_cons_cons,
          List.flatten_cons, select, h, Option.map_some]
        refine Custody.Supplied.boot (b := b.visit i) forecast ?_ ih
        rcases run with stop | complete
        · exact .inl stop
        · right
          intro ram cpu plan ie tail irq f
          obtain ⟨c, live, rest⟩ := complete ram cpu plan ie tail irq f
          exact ⟨c, relabel live i, rest⟩

#print axioms supplied
end FormLang.Architecture.ServiceResident.Grant.Restart.Roster
