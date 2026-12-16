import FormLang.Architecture.ServiceResidentGrantRate

namespace FormLang.Architecture.ServiceResident.Grant.Restart
open Sys.KResident
open Sys.KService (Account Request Response)
open Sys.KServiceSession (Frame)
open Sys.KServiceRecovery (Job price)
open Sys.KResident.Rate (Snapshot Record)

/-- All settled debits in the principal's projection, including silent recovery. -/
def paid : Record → Option Job
  | .paid j _ _ => some j
  | _ => none

theorem tickets {i a xs z} (tr : Rate.Trace i a xs z) :
    ((xs.filterMap paid).map (fun j => j.q.epoch)) =
      List.range' a.account.epoch (xs.filterMap Record.sample).length := by
  induction tr with
  | nil => rfl
  | cons head _ ih =>
    cases head with
    | reject => exact ih
    | reopen _ matched => cases matched.elim id id; exact ih
    | paid j _ _ =>
      simp only [List.filterMap_cons, paid, Record.sample, List.map_cons, List.length_cons,
        List.range'_succ, ih, j.ready.1]
      <;> rfl

theorem balance {i a xs z} (tr : Rate.Trace i a xs z) :
    ((xs.filterMap paid).map (fun j => price j.q)).sum + z.account.fuel = a.account.fuel := by
  induction tr with
  | nil => exact Nat.zero_add _
  | cons head _ ih =>
    cases head with
    | reject => exact ih
    | reopen _ matched => cases matched.elim id id; exact ih
    | paid j _ _ =>
      simp only [List.filterMap_cons, paid, List.map_cons, List.sum_cons, Nat.add_assoc, ih]
      exact (Nat.add_comm _ _).trans j.debited.1

theorem granted_sub (xs : List Record) :
    (xs.filterMap granted).Sublist (xs.filterMap paid) := by
  induction xs with
  | nil => exact .slnil
  | cons x xs ih =>
    cases x with
    | reject | reopen => exact ih
    | paid j _ issued =>
      cases issued with
      | false => exact .cons j ih
      | true => exact .cons_cons j ih

#print axioms tickets
#print axioms balance
#print axioms granted_sub

end FormLang.Architecture.ServiceResident.Grant.Restart
