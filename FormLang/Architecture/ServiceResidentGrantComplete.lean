import FormLang.Architecture.ServiceResidentGrantRate

namespace FormLang.Architecture.ServiceResident.Grant
open Sys.KResident
open Sys.KServiceRecovery (Job price)

/-- Without unissued debits, grants account for every resident fuel and epoch change. -/
theorem exact_balance {i a xs z} (tr : Rate.Trace i a xs z)
    (all : ∀ j t, Rate.Record.paid j t false ∉ xs) :
    ((xs.filterMap granted).map fun j => price j.q).sum + z.account.fuel = a.account.fuel ∧
    a.account.epoch + (xs.filterMap granted).length = z.account.epoch := by
  induction tr with
  | nil => simp
  | cons step _ ih =>
    specialize ih fun j t mem => all j t (List.mem_cons_of_mem _ mem)
    cases step with
    | reject => exact ih
    | reopen _ matched => cases matched.elim id id; exact ih
    | paid j _ issued =>
      cases issued with
      | false => exact (all j _ List.mem_cons_self).elim
      | true =>
        simp only [List.filterMap_cons, granted, List.map_cons, List.sum_cons, List.length_cons]
        constructor
        · rw [Nat.add_assoc, ih.1, Nat.add_comm]
          exact j.debited.1
        · rw [← Nat.add_assoc, Nat.add_right_comm]; exact ih.2

end FormLang.Architecture.ServiceResident.Grant
