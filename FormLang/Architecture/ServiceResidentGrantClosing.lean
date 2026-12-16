import FormLang.Architecture.ServiceResidentGrantLane
import FormLang.Architecture.ServiceResidentGrantComplete

namespace FormLang.Architecture.ServiceResident.Grant
open Sys.KResident
open Sys.KServiceRecovery (Job price)

/-- Matching every grant with no unissued debits determines the resident account. -/
theorem exact_rows {i a xs z es} (tr : Rate.Trace i a xs z)
    (all : ∀ j t, Rate.Record.paid j t false ∉ xs)
    (m : Matched a.account (owned i es) (xs.filterMap granted))
    {row : Sys.KService.Account}
    (fuel : row.fuel + ((owned i es).map Entry.charge).sum = a.account.fuel)
    (epoch : row.epoch = a.account.epoch +
      ((owned i es).map fun e => Sys.KServiceLedger.tickets e.response).sum) :
    row = z.account := by
  obtain ⟨_, _, charges, tickets⟩ := m.rows
  obtain ⟨spent, count⟩ := exact_balance tr all
  rw [charges, Nat.add_comm] at fuel
  rw [tickets, m.length, count] at epoch
  have balance : row.fuel = z.account.fuel := Nat.add_left_cancel (fuel.trans spent.symm)
  change Sys.KService.Account.mk row.epoch row.fuel = z.account
  rw [epoch, balance]

#print axioms exact_rows
end FormLang.Architecture.ServiceResident.Grant
