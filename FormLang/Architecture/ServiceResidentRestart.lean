import FormLang.Architecture.ServiceResidentRestartLive
import FormLang.Architecture.ServiceResidentRestartWire
import FormLang.Architecture.ServiceResidentRestartBridge
import FormLang.Architecture.ServiceResidentRestartRecovery
import FormLang.Architecture.ServiceResidentRestartLoss
import FormLang.Architecture.ServiceResidentRestartRollback
import FormLang.Architecture.ServiceResidentRestartSegment
import FormLang.Architecture.ServiceResidentRestartUnsent

namespace FormLang.Architecture.ServiceResident.Grant.Restart
open Sys.KResident Sys.KResident.Review
open Sys.KService (Account Request Response)
open Sys.KServiceSession (Frame)
open Sys.KServiceRecovery (Job)
open Sys.KResident.Rate (Snapshot Record)

/-- A single principal's checked history. The authenticated assignment to
slots, serialized snapshot evidence and clock samples are supplied externally.
There is no premise of successful receive, delivery or acknowledgement. -/
structure Audit (p : Nat) (a : Snapshot) (ps : List Part) (z : Snapshot) (xs : List Record) : Prop where
  source : Recorded p a ps z xs
  trace : Rate.Trace p a xs z
  numbers : (xs.filterMap paid).map (fun j => j.q.epoch) =
    List.range' a.account.epoch (xs.filterMap Record.sample).length
  fuel : ((xs.filterMap paid).map (fun j => Sys.KServiceRecovery.price j.q)).sum + z.account.fuel = a.account.fuel
  order : (xs.filterMap paid).Pairwise (fun j k => j.q.epoch < k.q.epoch)
  unpublished : xs.filterMap silent = omissions p a ps
  count : a.account.epoch + (xs.filterMap granted).length + (omissions p a ps).length = z.account.epoch
  prefixes : ∀ es, Charged ps es → Linked p a xs z es
  runs : ∀ env, ∃ es, Sessions env 0 ps es

/-- The record log is fixed before any restart environment is selected.
This also covers changes of slot, incomplete turns, and empty histories. -/
theorem execute {p a ps z} (ok : replay p a ps = some z) : ∃ xs, Audit p a ps z xs := by
  obtain ⟨xs,source,tr,link⟩ := recorded ok
  refine ⟨xs,source,tr,tickets tr,balance tr,increasing tr,source.silent,?_,link,
    fun env => sessions ok env 0⟩
  have len := congrArg List.length (tickets tr)
  rw [List.length_map,List.length_range'] at len
  rw [Nat.add_assoc,← source.silent,← unpaid_count,len,tr.meter.2.1]

/-- For the same boots and arbitrary input schedules, the selected charged
rows have exact compiled answers (see Linked.recover). The difference from
the durable debit consists of the costs of omitted paid jobs, not a refund. -/
theorem Audit.observe {p a ps z xs} (h : Audit p a ps z xs) {env es}
    (r : Sessions env 0 ps es) :
    Linked p a xs z es ∧ (es.map fun e => e.post.epoch).Pairwise (· < ·) ∧
      ∃ absent : List Job, absent.Sublist (xs.filterMap paid) ∧
        a.account.epoch + es.length + absent.length = z.account.epoch ∧
        (es.map Entry.charge).sum + (absent.map (fun j => Sys.KServiceRecovery.price j.q)).sum +
          z.account.fuel = a.account.fuel := by
  have l := h.prefixes _ r.charged
  exact ⟨l,l.charged.2.2.2,l.loss⟩

/-- A later boot must start from the very snapshot at the corresponding
cut in the original record history. Its bucket cannot be silently reset. -/
theorem Audit.boundary {p a ps qs z xs} (h : Audit p a (ps ++ qs) z xs) :
    ∃ b ys zs, xs = ys ++ zs ∧ replay p a ps = some b ∧ replay p b qs = some z ∧
      Rate.Trace p a ys b ∧ Rate.Trace p b zs z := by
  obtain ⟨b,ys,zs,cut,left,right⟩ := h.source.cut
  exact ⟨b,ys,zs,cut,left.replays.1,right.replays.1,left.replays.2,right.replays.2⟩

#print axioms execute
#print axioms Audit.observe
#print axioms Audit.boundary
#print axioms Linked.recover
#print axioms replay_denied
#print axioms window
#print axioms rollback
#print axioms visit_iff

end FormLang.Architecture.ServiceResident.Grant.Restart
