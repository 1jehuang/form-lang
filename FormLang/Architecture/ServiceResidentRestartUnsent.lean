import FormLang.Architecture.ServiceResidentRestartIssued
import FormLang.Architecture.ServiceResidentRestartExact

namespace FormLang.Architecture.ServiceResident.Grant.Restart
open Sys.KResident Sys.KResident.Review
open Sys.KService (Account Request Response)
open Sys.KServiceSession (Frame)
open Sys.KServiceRecovery (Job price)
open Sys.KResident.Rate (Snapshot Record)

/-- A projected debit without predictor submission. -/
def silent : Record → Option Job
  | .paid j _ false => some j
  | _ => none

/-- Follow the supplied principal's snapshots, collecting silent jobs in order. -/
def omissions (p : Nat) (a : Snapshot) : List Part → List Job
  | [] => []
  | .boot v :: ps => omissions p ((v.run a).getD a) ps
  | .gap g :: ps => (silent (g.action p a)).toList ++ omissions p g.db ps

private theorem submitted {xs} (h : AllPaid xs) : xs.filterMap silent = [] := by
  induction h with
  | nil => rfl
  | cons _ ih => exact ih

theorem Recorded.silent {p a ps z xs} (r : Recorded p a ps z xs) :
    xs.filterMap Restart.silent = omissions p a ps := by
  induction r with
  | nil => rfl
  | @boot a b z ps xs ys v book _ ih =>
    obtain ⟨h,m,u,n,_,_,start,here,approved,last,_,_,all,_⟩ := book
    have run : v.run a = some b := Visit.run_iff.mpr ⟨h,m,u,n,start,here,approved,last⟩
    rw [List.filterMap_append, submitted all, List.nil_append, omissions, run]
    exact ih
  | @gap a b z ps ys g ok _ ih =>
    simp only [Lost.run] at ok
    split at ok <;> cases ok
    rw [omissions, List.filterMap_cons, ih]
    cases Restart.silent (g.action p a) <;> rfl

theorem unpaid_count (xs : List Record) :
    (xs.filterMap paid).length = (xs.filterMap granted).length + (xs.filterMap silent).length := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    cases x with
    | reject | reopen => exact ih
    | paid j t issued =>
      cases issued with
      | false => exact congrArg Nat.succ ih
      | true => exact (congrArg Nat.succ ih).trans (Nat.succ_add _ _).symm

#print axioms Recorded.silent
#print axioms unpaid_count

end FormLang.Architecture.ServiceResident.Grant.Restart
