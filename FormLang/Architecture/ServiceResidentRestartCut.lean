import FormLang.Architecture.ServiceResidentRestartDefs

namespace FormLang.Architecture.ServiceResident.Grant.Restart
open Sys.KResident Sys.KResident.Review
open Sys.KService (Account Request Response)
open Sys.KServiceSession (Frame)
open Sys.KServiceRecovery (Job price)
open Sys.KResident.Rate (Snapshot Record)

/-- Both sides of a cut replay the same principal's projected history. -/
theorem split {p a xs ys z} : replay p a (xs ++ ys) = some z ↔
    ∃ b, replay p a xs = some b ∧ replay p b ys = some z := by
  simp only [replay, List.foldlM_append, Option.bind_eq_bind, Option.bind_eq_some_iff]

theorem rejected {p a xs} (bad : replay p a xs = none) (ys : List Part) :
    replay p a (xs ++ ys) = none := by
  unfold replay at bad ⊢
  rw [List.foldlM_append, bad]
  rfl

theorem locked {p a xs b t z} (first : replay p a xs = some b)
    (all : replay p a (xs ++ t) = some z) : replay p b t = some z := by
  simpa only [first, Option.some.injEq, exists_eq_left'] using split.mp all

#print axioms split
#print axioms rejected
#print axioms locked

end FormLang.Architecture.ServiceResident.Grant.Restart
