import FormLang.Architecture.ServiceResidentConformBoot
import FormLang.Architecture.ServiceResidentConformJobs
import FormLang.Architecture.ServiceResidentConformWindow
import FormLang.Architecture.ServiceResidentConformPosted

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

/-- A single reviewed reservation plan related to one actual publication
prefix. The review is evidence about supplied snapshots, not proof of the
identity of the sender or of durable or non-rollback storage. -/
structure Receipt (h : Header) (old : Book) (visits : List Exchange)
    (w : Sys.KResident.State) (fresh : Book) (bs : List Batch)
    (tape : Sys.KResident.Stream.Trace) (d : Status) (actual : List Entry) (dst : Result) : Prop where
  verified : Verified h old visits w fresh bs tape
  compared : Agrees d 0 (rx dst) tape.input
  issued : Bound tape.input tape.output tape.entries actual dst

variable {ram : BootByteWalk.Bytes} {cpu x : XSt} {plan : ServicePilotProbeBoot.Plan}
variable {ie : Bool} {st d : Status} {irq : Mask.Supply} {q : List Pulse}
variable {h : Header} {b : Batch} {s y v : S} {j n : Nat}
variable {f : Controller.Inputs} {rows : List Row} {out : End}
variable {xs : List Leg} {dst : Result}
variable {p r : Port} {k m : Nat} {t : S} {z : Scrub.S}
variable {u w : Sys.KResident.State} {input output : List UInt8} {bs : List Batch} {es : List Entry}
variable {old fresh : Book} {visits : List Exchange} {g : Header}
variable {tape : Sys.KResident.Stream.Trace} {actual : List Entry}

theorem receipt (r : Bootstrap.Run ram x ie st d irq q v h b s j y f rows out xs dst)
    (proof : Verified g old visits w fresh bs tape)
    (test : overlap d 0 (rx dst) tape.input = true) :
    g = h ∧ Receipt h old visits w fresh bs tape d (log rows xs) dst := by
  have same := overlap_iff.mp test
  obtain ⟨rfl,bound⟩ := bind r proof.run same
  exact ⟨rfl, proof, same, bound⟩

theorem Receipt.success (r : Receipt h old visits w fresh bs tape d actual dst)
    (ok : dst = .exit true t z) : ServiceResident.Raw.window d 0 t.rx = tape.input ∧
    actual = tape.entries ∧ t.sent = tape.output := by
  obtain ⟨entries,n,sent⟩ := r.issued.complete ok
  have eq := r.compared
  rw [ok] at eq
  exact ⟨exact_input eq n, entries.symm, sent⟩

#print axioms Receipt
#print axioms receipt
#print axioms Receipt.success

end FormLang.Architecture.ServiceResidentWitnessElf.Conform
