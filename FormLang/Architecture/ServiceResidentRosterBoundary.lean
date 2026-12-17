import FormLang.Architecture.ServiceResidentRosterCuts

namespace FormLang.Architecture.ServiceResident.Grant.Restart.Roster
open Sys.KResident Sys.KResident.Review
open Sys.KResident.Rate (Snapshot)

theorem Shared.boundary {r xs ys rows} (ok : Shared r (xs ++ ys) rows) :
    ∃ front back, rows = front ++ back ∧ Shared r xs front ∧ Shared r ys back ∧
      ∀ p, history p (xs ++ ys) rows = history p xs front ++ history p ys back := by
  induction xs generalizing rows with
  | nil => exact ⟨[], rows, rfl, .nil, ok, fun _ => rfl⟩
  | cons e xs ih =>
    cases ok with
    | cons one rest =>
      obtain ⟨front, back, rfl, left, right, split⟩ := ih rest
      refine ⟨_ :: front, back, rfl, .cons one left, right, ?_⟩
      intro p
      have h := split p
      unfold history at h ⊢
      simp only [List.cons_append, List.zipWith_cons_cons, List.flatten_cons, h, List.append_assoc]

#print axioms Shared.boundary
end FormLang.Architecture.ServiceResident.Grant.Restart.Roster
