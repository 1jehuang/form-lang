import FormLang.Sys.KResidentReviewAccepted
import FormLang.Sys.KResidentRateHistory

/-! Check projected exchanges for a fixed principal. This neither authenticates
that principal nor establishes that physical events occurred. -/
namespace FormLang.Architecture.ServiceResident.Grant.Restart
open Sys.KResident Sys.KResident.Review
open Sys.KService (Account Request Response)
open Sys.KServiceSession (Frame)
open Sys.KServiceRecovery (Job price)
open Sys.KResident.Rate (Snapshot Record)

def check (h : Header) (s : State) (m : Book) : List Exchange → Option (State × Book)
  | [] => some (s, m)
  | a :: rest =>
    match Stream.step? h s a.data with
    | some (.turn t) =>
      match confirm? h s m a.data a.retained a.rows with
      | some (next, true) => check h t.after next rest
      | _ => none
    | _ => none

theorem check_iff {h s m xs u n} :
    check h s m xs = some (u,n) ↔ Approved h s m xs u n := by
  constructor
  · induction xs generalizing s m with
    | nil =>
      intro ok
      cases ok
      exact .nil _ _
    | cons a rest ih =>
      rw [check]
      split
      · split
        · exact fun ok => .cons (by assumption) (by assumption) (ih ok)
        · intro ok; cases ok
      · intro ok; cases ok
  · intro approved
    induction approved with
    | nil => rfl
    | cons turn settled _ ih => simp only [check, turn, settled, ih]

theorem sticky {h s m xs} (bad : check h s m xs = none) (ys : List Exchange) :
    check h s m (xs ++ ys) = none := by
  induction xs generalizing s m with
  | nil => cases bad
  | cons a rest ih =>
    rw [List.cons_append, check]
    rw [check] at bad
    split at bad
    · split at bad
      · exact ih bad
      · rfl
    · rfl

#print axioms check_iff
#print axioms sticky
end FormLang.Architecture.ServiceResident.Grant.Restart
