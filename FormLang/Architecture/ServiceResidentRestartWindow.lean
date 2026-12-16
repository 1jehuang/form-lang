import FormLang.Architecture.ServiceResidentRestartExact
import FormLang.Architecture.ServiceResidentReviewPaid

namespace FormLang.Architecture.ServiceResident.Grant.Restart
open Sys.KResident
open Sys.KService (Account Request Response)
open Sys.KServiceSession (Frame)
open Sys.KServiceRecovery (Job price)
open Sys.KResident.Rate (Snapshot Record)

/-- Count all paid jobs in a principal's projected interval, including silent recovery. -/
theorem window {p a pre xs post z d} (tr : Rate.Trace p a (pre ++ xs ++ post) z)
    (time : Rate.Within d (xs.filterMap Record.sample)) :
    ∃ b c, Rate.Trace p a pre b ∧ Rate.Trace p b xs c ∧ Rate.Trace p c post z ∧
      (xs.filterMap paid).length ≤ Rate.limit b.account.epoch d ∧
      b.account.epoch + (xs.filterMap paid).length = c.account.epoch ∧
      ((xs.filterMap paid).map (fun j => price j.q)).sum + c.account.fuel = b.account.fuel := by
  obtain ⟨c, front, right⟩ := tr.cut
  obtain ⟨b, left, mid⟩ := front.cut
  obtain ⟨debits, epoch, _, room⟩ := mid.meter
  have count := congrArg List.length (tickets mid)
  rw [List.length_map, List.length_range'] at count
  refine ⟨b, c, left, mid, right, ?_, ?_, balance mid⟩
  · rw [count]
    exact Nat.le_min.mpr ⟨debits.bound time, room⟩
  · rw [count, epoch]

theorem concat {p a xs b ys c} (l : Rate.Trace p a xs b) (r : Rate.Trace p b ys c) :
    Rate.Trace p a (xs ++ ys) c := by
  induction l with
  | nil => exact r
  | cons step _ ih => exact .cons step (ih r)

#print axioms window
#print axioms concat

end FormLang.Architecture.ServiceResident.Grant.Restart
