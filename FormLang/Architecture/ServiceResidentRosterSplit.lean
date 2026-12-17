import FormLang.Architecture.ServiceResidentRosterDefs

namespace FormLang.Architecture.ServiceResident.Grant.Restart.Roster
open Sys.KResident Sys.KResident.Review
open Sys.KResident.Rate (Snapshot)

theorem append (a : Directory) (xs ys : List Event) :
    run a (xs ++ ys) = (run a xs).bind fun z => run z ys := by
  unfold run
  rw [List.foldlM_append]
  rfl

theorem split_run {a z xs ys} (ok : run a (xs ++ ys) = some z) :
    ∃ t, run a xs = some t ∧ run t ys = some z := by
  rw [append] at ok
  cases h : run a xs with
  | none => simp [h] at ok
  | some t => exact ⟨t, rfl, by simpa [h] using ok⟩

theorem refused {a xs} (bad : run a xs = none) (ys : List Event) :
    run a (xs ++ ys) = none := by
  rw [append, bad]
  rfl

#print axioms append
#print axioms split_run
#print axioms refused
end FormLang.Architecture.ServiceResident.Grant.Restart.Roster
