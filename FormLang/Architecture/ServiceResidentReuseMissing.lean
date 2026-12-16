import FormLang.Architecture.ServiceResidentReuseGap
import FormLang.Architecture.ServiceResidentRestartUnsent

namespace FormLang.Architecture.ServiceResident.Grant.Restart.Reuse
open Backend.X64 (XSt)
open ServiceResidentWitnessElf
open Sys.KResident Sys.KResident.Review
open Sys.KResident.Rate (Snapshot Record)
open ServiceResidentBus (Pulse ticks events)
open Hardware.ServiceDma (Reply)
open ServiceResidentDma (Event)
open ServicePilotLiveDecode (bytes)

/-- Replay retains every abandoned debit in order, regardless of settlement. -/
theorem missing {p a ps z xs} (r : Recorded p a ps z xs) :
    (abandoned p a ps).Sublist (xs.filterMap paid) := by
  induction r with
  | nil => exact .slnil
  | @boot a b z ps xs ys v book _ ih =>
    obtain ⟨h,m,u,n,_,_,start,here,approved,last,_⟩ := book
    have run : v.run a = some b := Visit.run_iff.mpr ⟨h,m,u,n,start,here,approved,last⟩
    rw [abandoned, run, List.filterMap_append]
    exact ih.trans (List.sublist_append_right _ _)
  | @gap a b z ps ys g ok _ ih =>
    have eq : b = g.db := ((g.allowed p a b).mp ok).1
    subst b
    rw [abandoned, List.filterMap_cons]
    cases paid (g.action p a) with
    | none => exact ih
    | some j => exact ih.cons_cons j

#print axioms missing

end FormLang.Architecture.ServiceResident.Grant.Restart.Reuse
