import FormLang.Architecture.ServiceResidentGrantOrder
import FormLang.Architecture.ServiceResidentGrantHeader
import FormLang.Architecture.ServiceResidentGrantHeadroom
import FormLang.Architecture.ServiceResidentGrantSplit
import FormLang.Architecture.ServiceResidentGrantHistory

/-! The link is checked on input data only. Require no guest poststate,
projected output, firmware timing, or eventual delivery. Lost payments are
allowed to exceed the number of issued guest rows, never the other way round. -/
namespace FormLang.Architecture.ServiceResident.Grant
open Sys.KResident
open Sys.KServiceRecovery (Job price)

open Sys.KService (Account)

/-- One snapshot per account at VM start. Durable history can include
rejections, reopens and a partially reserved final batch. A suffix of
issued jobs might never be released by the host. -/
structure Lane (h : Header) (bs : List Batch) (i : Nat) (a : Rate.Snapshot)
    (xs : List Rate.Record) (z : Rate.Snapshot) : Prop where
  start : a.account = bank h.accounts i
  steps : Rate.Trace i a xs z
  live : Continuous xs
  sent : ∃ tail, (xs.filterMap granted).map Job.f =
    ((bs.flatMap Batch.submitted).filter fun f => i == f.owner) ++ tail

/-- A charged prefix, with all unexecuted debits retained as slack and
arbitrary rate slice bounds on durable samples, not on guest time. -/
structure Posting (i : Nat) (a : Rate.Snapshot) (xs : List Rate.Record)
    (z : Rate.Snapshot) (es : List Entry) : Prop where
  jobs : ∃ done rest, xs.filterMap granted = done ++ rest ∧
    Matched a.account (owned i es) done
  billed : ((owned i es).map Entry.charge).sum + z.account.fuel ≤ a.account.fuel
  charged : a.account.epoch + (owned i es).length ≤ z.account.epoch
  metered : ∀ {d}, Rate.Within d (xs.filterMap Rate.Record.sample) →
    (owned i es).length ≤ Rate.limit a.account.epoch d

variable {h : Header} {bs : List Batch} {i : Nat} {a z : Rate.Snapshot}
  {xs : List Rate.Record} {es : List Entry}

theorem posting {done rest} (paid : Rate.Trace i a xs z)
    (cut : xs.filterMap granted = done ++ rest) (m : Matched a.account (owned i es) done) :
    Posting i a xs z es := by
  obtain ⟨cost,epoch⟩ := balance paid cut
  refine ⟨⟨done,rest,cut,m⟩,?_,?_,fun time => ?_⟩
  · rw [m.rows.2.2.1]; omega
  · rw [m.length]; omega
  · have cap := count paid time
    rw [cut,List.length_append] at cap
    rw [m.length]; omega

/-- The row at the actual readback point can lag durable storage. It
cannot show a later epoch or less fuel than the durable successor. -/
theorem Posting.rows (p : Posting i a xs z es) {row : Account}
    (fuel : row.fuel + ((owned i es).map Entry.charge).sum = a.account.fuel)
    (epoch : row.epoch = a.account.epoch +
      ((owned i es).map fun e => Sys.KServiceLedger.tickets e.response).sum) :
    row.epoch = a.account.epoch + (owned i es).length ∧
    row.epoch ≤ z.account.epoch ∧ z.account.fuel ≤ row.fuel := by
  obtain ⟨_,_,_,m⟩ := p.jobs
  rw [m.rows.2.2.2] at epoch
  have := p.billed
  exact ⟨epoch, Nat.le_trans (Nat.le_of_eq epoch) p.charged, by omega⟩

#print axioms posting
#print axioms Posting.rows
end FormLang.Architecture.ServiceResident.Grant
