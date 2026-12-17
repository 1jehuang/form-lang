import FormLang.Architecture.ServiceResidentCustodyAccount
import FormLang.Architecture.ServiceResidentCustodyBoundary
import FormLang.Architecture.ServiceResidentCustodyGate
import FormLang.Architecture.ServiceResidentCustodyMissing
import FormLang.Architecture.ServiceResidentCustodyRealize
import FormLang.Architecture.ServiceResidentCustodyRepeat
import FormLang.Architecture.ServiceResidentCustodyStale

namespace FormLang.Architecture.ServiceResidentWitnessElf.Custody
open Backend.X64
open ServicePilotWirePoll (Status)
open Sys.KResident
open Sys.KResident.Review (Book Exchange Approved start? start_iff view)
open Sys.KResident.Rate (Snapshot Record)
open Sys.KServiceRecovery (Job)
open ServiceResident
open ServiceResident.Grant (Verified offered)
open ServiceResident.Grant.Restart (Part Visit Lost Linked Audit replay Charged)
open ServiceResidentBus (Pulse ticks)
open Circulate (Row End)
open Roundtrip (Leg Result)
/-- One durable-evidence check fixes the principal history before the
volatile boot inputs, crash points, and publication prefixes are chosen.
The checker does not authenticate slots or protect snapshots itself. -/
structure Certificate (p : Nat) (a : Snapshot) (ps : List Part) (z : Snapshot)
    (xs : List Record) (all : List Entry) : Prop where
  checked : replay p a ps = some z
  audit : Audit p a ps z xs
  full : Supplied ps all
  crashes : (abandoned p a ps).Sublist (xs.filterMap Grant.Restart.paid)
  epoch : a.account.epoch + all.length + (abandoned p a ps).length = z.account.epoch
  fuel : (all.map Entry.charge).sum +
    ((abandoned p a ps).map (fun j => Sys.KServiceRecovery.price j.q)).sum +
    z.account.fuel = a.account.fuel

/-- No guest, controller, ACK, or service-completion premise. Full boots
are realizable in the fixed 64-bit projection, not on physical hardware. -/
theorem execute {p a ps z} (ok : replay p a ps = some z) :
    ∃ xs all, Certificate p a ps z xs all := by
  obtain ⟨xs,audit⟩ := Grant.Restart.execute ok
  obtain ⟨all,run,epoch,fuel⟩ := realize audit.source
  exact ⟨xs,all,ok,audit,run,lost audit.source,epoch,fuel⟩

/-- A reservation missing from the selected prefix is not refunded. The
complete list is split into actual and missing rows, in order, separately
from jobs debited on paths abandoned before any booted publication. -/
theorem Certificate.observe {p a ps z xs all es} (c : Certificate p a ps z xs all)
    (o : Observed ps es) :
    Linked p a xs z es ∧ es.Sublist all ∧ (es.map fun e => e.post.epoch).Pairwise (· < ·) ∧
      ∃ absent : List Entry, absent.Sublist all ∧
        (∀ e, e ∈ absent ↔ e ∈ all ∧ e ∉ es) ∧
        a.account.epoch + es.length + absent.length + (abandoned p a ps).length = z.account.epoch ∧
        (es.map Entry.charge).sum + (absent.map Entry.charge).sum +
          ((abandoned p a ps).map (fun j => Sys.KServiceRecovery.price j.q)).sum +
          z.account.fuel = a.account.fuel := by
  have link := c.audit.prefixes es (o.charged c.checked)
  obtain ⟨absent,sub,count,bill,mem⟩ := missing c.checked c.full o
  refine ⟨link,c.full.includes o c.checked,link.charged.2.2.2,absent,sub,mem,?_,?_⟩
  · rw [Nat.add_assoc a.account.epoch es.length, count, c.epoch]
  · rw [bill,c.fuel]

/-- Split both the actual observations and the original record audit at
any restart boundary. The very same checkpoint ends the first segment
and starts the second, even if the slot number changes. -/
theorem Certificate.cut {p a ps qs z xs all es} (c : Certificate p a (ps ++ qs) z xs all)
    (o : Observed (ps ++ qs) es) :
    ∃ b ys zs left right, xs = ys ++ zs ∧ es = left ++ right ∧
      replay p a ps = some b ∧ replay p b qs = some z ∧
      Rate.Trace p a ys b ∧ Rate.Trace p b zs z ∧
      Observed ps left ∧ Observed qs right ∧ Charged ps left ∧ Charged qs right := by
  obtain ⟨b,ys,zs,logs,first,second,tr,rest⟩ := c.audit.boundary
  obtain ⟨left,right,seen,l,r⟩ := o.splice
  exact ⟨b,ys,zs,left,right,logs,seen,first,second,tr,rest,l,r,l.charged first,r.charged second⟩

#print axioms execute
#print axioms Certificate.observe
#print axioms Certificate.cut
#print axioms Live.at_row
#print axioms Live.account
#print axioms Live.service
#print axioms Observed.rollback
#print axioms Observed.stale
#print axioms repeatable

end FormLang.Architecture.ServiceResidentWitnessElf.Custody
