import FormLang.Architecture.ServiceResidentConformReceipt
import FormLang.Architecture.ServiceResidentConformRetire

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

/-- Successful receipts agree on the tape and live accounts, not necessarily private records. -/
theorem unique (r : Bootstrap.Run ram x ie st d irq q v h b s j y f rows out xs dst)
    (cert : Receipt h old visits w fresh bs tape d (log rows xs) dst) {old' visits' w' fresh' bs' tape'}
    (other : Receipt h old' visits' w' fresh' bs' tape' d (log rows xs) dst) (yes : dst = .exit true t z) :
    tape.input = tape'.input ∧ tape.output = tape'.output ∧ tape.entries = tape'.entries ∧
    w.count = w'.count ∧ ∀ i, i < 16 → (view old i).account = (view old' i).account ∧
      (view fresh i).account = (view fresh' i).account := by
  obtain ⟨input, entries, output⟩ := cert.success yes
  obtain ⟨input', entries', output'⟩ := other.success yes
  obtain ⟨count, live⟩ := retirement r cert yes
  obtain ⟨count', live'⟩ := retirement r other yes
  refine ⟨input.symm.trans input', output.symm.trans output', entries.symm.trans entries',
    count.trans count'.symm, ?_⟩
  intro i hi
  obtain ⟨_, lane, _⟩ := cert.verified.paid i
  obtain ⟨_, lane', _⟩ := other.verified.paid i
  exact ⟨lane.start.trans lane'.start.symm, (live i hi).symm.trans (live' i hi)⟩

#print axioms unique
end FormLang.Architecture.ServiceResidentWitnessElf.Conform
