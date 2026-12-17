import FormLang.Architecture.ServiceResidentRosterProjection
import FormLang.Architecture.ServiceResidentRosterSplit

namespace FormLang.Architecture.ServiceResident.Grant.Restart.Roster
open Sys.KResident Sys.KResident.Review
open Sys.KResident.Rate (Snapshot)

theorem checkpoint {a z xs ys} (ok : run a (xs ++ ys) = some z) :
    ∃ t, run a xs = some t ∧ run t ys = some z ∧
      ∀ p x, a p = some x → ∃ m y, t p = some m ∧ z p = some y ∧
        replay p x (parts p xs) = some m ∧ replay p m (parts p ys) = some y ∧
        ∀ v, replay p x (parts p xs) = some v → v = m := by
  obtain ⟨t, preRun, postRun⟩ := split_run ok
  refine ⟨t, preRun, postRun, ?_⟩
  intro p x hx
  obtain ⟨m, hm, left⟩ := (projection preRun p).2 x hx
  obtain ⟨y, hy, right⟩ := (projection postRun p).2 m hm
  exact ⟨m, y, hm, hy, left, right, fun _ hv => Option.some.inj (hv.symm.trans left)⟩

#print axioms checkpoint
end FormLang.Architecture.ServiceResident.Grant.Restart.Roster
