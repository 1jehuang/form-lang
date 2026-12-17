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
open Sys.KServiceRecovery (Job price)
variable {ram : BootByteWalk.Bytes} {cpu x : XSt} {plan : ServicePilotProbeBoot.Plan}
variable {ie : Bool} {st d : Status} {irq : Mask.Supply} {q : List Pulse}
variable {h : Header} {b : Batch} {s y v : S} {j n : Nat}
variable {f : Controller.Inputs} {rows : List Row} {out : End}
variable {xs : List Leg} {dst : Result}
variable {p r : Port} {k m : Nat} {t : S} {z : Scrub.S}
variable {u w : Sys.KResident.State} {input output : List UInt8} {bs : List Batch} {es : List Entry}
variable {old fresh : Book} {visits : List Exchange} {g : Header}
variable {tape : Sys.KResident.Stream.Trace} {actual : List Entry}

theorem live_balance (r : Bootstrap.Run ram x ie st d irq q v h b s j y f rows out xs dst)
    (cert : Receipt h old visits w fresh bs tape d (log rows xs) dst)
    (next : dst = .next p) (i : Nat) (hi : i < 16) :
    let a := Admission.account Admission.bankLayout p.cpu i
    a.fuel + ((owned i (log rows xs)).map Entry.charge).sum = (view old i).account.fuel := by
  obtain ⟨_, lane, _⟩ := cert.verified.paid i
  rw [lane.start]
  exact (r.accounts next i hi).1

theorem live (r : Bootstrap.Run ram x ie st d irq q v h b s j y f rows out xs dst)
    (cert : Receipt h old visits w fresh bs tape d (log rows xs) dst)
    (next : dst = .next p) (i : Nat) (hi : i < 16) :
    let a := Admission.account Admission.bankLayout p.cpu i
    a.epoch = (view old i).account.epoch + (owned i (log rows xs)).length ∧
    a.epoch ≤ (view fresh i).account.epoch ∧ (view fresh i).account.fuel ≤ a.fuel := by
  obtain ⟨_, _, lane, posting, _⟩ := lanes cert.verified cert.issued i
  refine posting.rows (row := Admission.account Admission.bankLayout p.cpu i)
    (live_balance r cert next i hi) ?_
  rw [lane.start]
  exact (r.accounts next i hi).2

#print axioms live_balance
#print axioms live

end FormLang.Architecture.ServiceResidentWitnessElf.Conform
