import FormLang.Architecture.ServiceResidentConformChoice
import FormLang.Architecture.ServiceResidentConformDebit

namespace FormLang.Architecture.ServiceResidentWitnessElf.Conform
open Backend.X64
open ServicePilotWirePoll (Status)
open Enroll (S machine)
open Sys.KResident (Header Batch Entry)
open Circulate (Row End invoice)
open Roundtrip (Port Turn Session Safe Final Leg Result)
open ServiceResidentBus (Pulse ticks)
open Bootstrap (Source log Endpoint Released)
open ServiceResidentWipe
open Sys.KResident (Dialogue play readBatch readBatch_iff readHeader readHeader_iff bank)
open Sys.KServiceSession (Frame)
open Sys.KService (Bank)
variable {ram : BootByteWalk.Bytes} {cpu x : XSt} {plan : ServicePilotProbeBoot.Plan}
variable {ie : Bool} {st d : Status} {irq : Mask.Supply} {q : List Pulse}
variable {h : Header} {b : Batch} {s y v : S} {j n : Nat}
variable {f : Controller.Inputs} {rows : List Row} {out : End}
variable {xs : List Leg} {dst : Result}
variable {p r : Port} {k m : Nat} {t : S} {z : Scrub.S}
variable {u w : Sys.KResident.State} {input output : List UInt8} {bs : List Batch} {es : List Entry}
open ServiceResident.Grant
open Sys.KResident (History owned)
open Sys.KResident.Review (Book view Exchange)
open Sys.KServiceRecovery (Job price)
variable {old fresh : Book} {visits : List Exchange} {g : Header}
variable {tape : Sys.KResident.Stream.Trace} {actual : List Entry}

/-- A publication and the reservation at its owner-local ordinal. Even
when transport fails, the *same* job accounts for the live debit and the
cancel or guest path. This does not identify the sender. -/
structure Authorized (ram : BootByteWalk.Bytes) (x : XSt) (h : Header)
    (f : Controller.Inputs) (st d : Status) (old fresh : Book) (bs : List Batch)
    (actual : List Entry) (k : Nat) (e : Entry) (row : Row) (job : Job) : Prop where
  observed : Bootstrap.Occurrence ram x h f st d 0 (bank h.accounts) actual k e row
  paid : ∃ records, AllPaid records ∧
    Lane h bs e.frame.owner (view old e.frame.owner) records (view fresh e.frame.owner) ∧
    Posting e.frame.owner (view old e.frame.owner) records (view fresh e.frame.owner) actual ∧
    (records.filterMap granted)[(owned e.frame.owner (actual.take k)).length]? = some job
  packet : e.frame = job.f
  post : e.post = job.after
  bill : e.charge = price job.q
  ticket : Sys.KServiceLedger.tickets e.response = 1
  initial : Admission.account Admission.bankLayout row.input e.frame.owner = job.a
  selected : Admission.account Admission.bankLayout row.sel e.frame.owner = job.a
  charged : Admission.account Admission.bankLayout row.report.charged e.frame.owner = job.after
  published : Admission.account Admission.bankLayout row.report.pub e.frame.owner = job.after
  cancelled : job.q.cancel = true → Issue.choice row.sel e = .cancel ∧ e.response = .cancelled
  ran : job.q.cancel = false → Issue.choice row.sel e = .run job.q ∧
    Reclaim.Reclaimed ram (f k) e job.q row.report.charged row.report.target.cpu
      row.report.result row.report.service

theorem authorized (r : Bootstrap.Run ram x ie st d irq q v h b s j y f rows out xs dst)
    (cert : Receipt h old visits w fresh bs tape d (log rows xs) dst)
    {e : Entry} (hit : (log rows xs)[k]? = some e) :
    ∃ row job, Authorized ram x h f st d old fresh bs (log rows xs) k e row job := by
  obtain ⟨row, o⟩ := r.atIndex hit
  obtain ⟨records, paid, lane, charged, _, _⟩ := lanes cert.verified cert.issued e.frame.owner
  obtain ⟨job, atJob, packet, post, bill, one⟩ := paid_at charged hit
  obtain ⟨initial, sel, debitEq, pub⟩ := debit o post bill one
  obtain ⟨cancel, run⟩ := decision o packet sel
  exact ⟨row, job, o, ⟨records, paid, lane, charged, atJob⟩, packet, post, bill, one,
    initial, sel, debitEq, pub, cancel, run⟩

#print axioms Authorized
#print axioms authorized

end FormLang.Architecture.ServiceResidentWitnessElf.Conform
