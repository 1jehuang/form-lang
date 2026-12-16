import FormLang.Architecture.ServiceResidentRestartExact
import FormLang.Sys.KResidentReviewDebit

namespace FormLang.Architecture.ServiceResident.Grant.Restart
open Sys.KResident Sys.KResident.Review
open Sys.KService (Account Request Response)
open Sys.KServiceSession (Frame)
open Sys.KServiceRecovery (Job price)
open Sys.KResident.Rate (Snapshot Record)

/-- In this principal's projection, even an unpublished debit retires its epoch. -/
theorem stale {p a xs z j} (tr : Rate.Trace p a xs z) (mem : j ∈ xs.filterMap paid)
    {f : Frame} {q} (read : f.decode = some q) (old : q.epoch ≤ j.q.epoch) (now : Int) :
    Rate.reserve z f now = (none, z) ∧ ∀ u, debit? z f u ≠ some true := by
  have ticket := List.mem_map_of_mem (f := fun k : Job => k.q.epoch) mem
  rw [tickets tr] at ticket
  have past : q.epoch < z.account.epoch := by
    rw [tr.meter.2.1]
    exact Nat.lt_of_le_of_lt old (List.mem_range'_1.mp ticket).2
  have no : Reservation.job z.account f = none := by
    apply Reservation.job_none.mpr
    intro r decoded ready
    cases Option.some.inj (read.symm.trans decoded)
    exact (Nat.ne_of_lt past) ready.1
  refine ⟨by simp [Rate.reserve, no], ?_⟩
  intro u h
  obtain ⟨_, _, _, ok, _⟩ := debit_paid.mp h
  rw [no] at ok
  contradiction

theorem increasing {p a xs z} (tr : Rate.Trace p a xs z) :
    (xs.filterMap paid).Pairwise (fun j k => j.q.epoch < k.q.epoch) := by
  have ordered : ((xs.filterMap paid).map (fun j => j.q.epoch)).Pairwise (· < ·) := by
    rw [tickets tr]
    exact List.pairwise_lt_range' 1
  exact List.pairwise_map.mp ordered

#print axioms stale
#print axioms increasing

end FormLang.Architecture.ServiceResident.Grant.Restart
