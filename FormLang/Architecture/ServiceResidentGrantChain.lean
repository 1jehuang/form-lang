import FormLang.Architecture.ServiceResidentGrantMatch

/-! An uninterrupted VM can end with an uncertain debit. Restarting after such a
debit requires a new initial snapshot, not the old VM. -/
namespace FormLang.Architecture.ServiceResident.Grant
open Sys.KResident
open Sys.KServiceRecovery (Job price)

open Sys.KService (Account)

inductive Chain : Account → List Job → Prop where
  | nil (a) : Chain a []
  | cons {j js} (rest : Chain j.after js) : Chain j.a (j::js)

/-- No new grants in this VM after a silent recovery. Rejections and
reopens are harmless. No requirement that a settled grant be sent. -/
def Continuous : List Rate.Record → Prop
  | [] => True
  | (.paid _ _ false)::tail => tail.filterMap granted = []
  | _::tail => Continuous tail

theorem chain {i a xs z} (tr : Rate.Trace i a xs z) (live : Continuous xs) :
    Chain a.account (xs.filterMap granted) := by
  induction tr with
  | nil => exact .nil _
  | cons head _ ih =>
    cases head with
    | reject => exact ih live
    | reopen i same =>
      have h := same.elim id id
      subst_vars
      exact ih live
    | paid j ok sent =>
      cases sent with
      | false =>
        simp only [Continuous] at live
        simp only [List.filterMap_cons, granted, live]
        exact .nil _
      | true => exact .cons (j := j) (ih live)

#print axioms chain
end FormLang.Architecture.ServiceResident.Grant
