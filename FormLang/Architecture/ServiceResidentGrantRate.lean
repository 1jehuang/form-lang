import FormLang.Sys.KResidentRate

namespace FormLang.Architecture.ServiceResident.Grant
open Sys.KResident
open Sys.KServiceRecovery (Job price)

/-- Only issued jobs, excluding debits recovered without an issue. -/
def granted : Rate.Record → Option Job
  | .paid j _ true => some j
  | _ => none

theorem approvals (xs : List Rate.Record) :
    (xs.filterMap granted).map (fun j => (j.q, price j.q)) = xs.filterMap Rate.Record.approval := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    cases x with
    | reject | reopen => exact ih
    | paid j t issued => cases issued <;> simp [List.filterMap_cons, granted, Rate.Record.approval, ih]

theorem fuel {i s xs u} (p : Rate.Trace i s xs u) :
    ((xs.filterMap granted).map (fun j => price j.q)).sum + u.account.fuel ≤ s.account.fuel := by
  have h := (Sys.KReservation.safety p.project ⟨Nat.le_refl _, Nat.le_refl _⟩).2.2
  rw [← approvals, List.map_map, List.map_map] at h
  exact h

theorem count {i s xs u d} (p : Rate.Trace i s xs u)
    (clock : Rate.Within d (xs.filterMap Rate.Record.sample)) :
    (xs.filterMap granted).length ≤ Rate.limit s.account.epoch d := by
  simpa only [← approvals, List.length_map] using p.bound clock

end FormLang.Architecture.ServiceResident.Grant
