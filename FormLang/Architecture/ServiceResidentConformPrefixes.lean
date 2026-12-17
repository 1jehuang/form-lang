import FormLang.Architecture.ServiceResidentConformReceipt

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
open ServiceResident.Grant
open Sys.KResident (History owned)
open Sys.KResident.Review (Book view Exchange)
variable {ram : BootByteWalk.Bytes} {cpu x : XSt} {plan : ServicePilotProbeBoot.Plan}
variable {ie : Bool} {st d : Status} {irq : Mask.Supply} {q : List Pulse}
variable {h : Header} {b : Batch} {s y v : S} {j n : Nat}
variable {f : Controller.Inputs} {rows : List Row} {out : End}
variable {xs : List Leg} {dst : Result}
variable {p r : Port} {k m : Nat} {t : S} {z : Scrub.S}
variable {u w : Sys.KResident.State} {input output : List UInt8} {bs : List Batch} {es : List Entry}
variable {old fresh : Book} {visits : List Exchange} {g : Header}
variable {tape : Sys.KResident.Stream.Trace} {actual : List Entry}

/-- Every live account before dispatch reflects exactly its issued prefix. -/
theorem before {e : Entry} {row : Row}
    (o : Bootstrap.Occurrence ram x h f st d 0 (bank h.accounts) actual k e row)
    (cert : Receipt h old visits w fresh bs tape d actual dst) (i : Nat) (hi : i < 16) :
    let a := Admission.account Admission.bankLayout row.input i
    let seen := owned i (actual.take k)
    a.fuel + (seen.map Entry.charge).sum = (view old i).account.fuel ∧
    a.epoch = (view old i).account.epoch + seen.length ∧
    a.epoch ≤ (view fresh i).account.epoch ∧ (view fresh i).account.fuel ≤ a.fuel := by
  obtain ⟨_, _, lane, _, prefixes, _⟩ := lanes cert.verified cert.issued i
  obtain ⟨t, hist, same⟩ := o.ledger
  obtain ⟨_, attempt⟩ := o.attempt
  have live := (attempt.before.live.held i hi).trans (same i hi)
  have acc := hist.accounting i
  rw [← lane.start, ← live] at acc
  exact ⟨acc.1, (prefixes k).rows acc.1 acc.2⟩

#print axioms before
end FormLang.Architecture.ServiceResidentWitnessElf.Conform
