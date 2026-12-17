import FormLang.Architecture.ServiceResidentConformReceipt
import FormLang.Architecture.ServiceResidentConformHolds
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

/-- STOP retains the reviewed accounts in the fixed 64-bit projection before
wiping. This says nothing about account contents after the scrub. -/
theorem retirement (r : Bootstrap.Run ram x ie st d irq q v h b s j y f rows out xs dst)
    (cert : Receipt h old visits w fresh bs tape d (log rows xs) dst)
    (yes : dst = .exit true t z) : w.count = (log rows xs).length ∧
    ∀ i, i < 16 → Admission.account Admission.bankLayout (machine t) i = (view fresh i).account := by
  cases r.rest with
  | refused => cases yes
  | drained debit same later =>
    obtain ⟨c, tail, live⟩ := retained later same yes
    have hist : Sys.KResident.History 0 (bank h.accounts) (log rows xs) (log rows xs).length c := by
      simpa only [log, List.length_append, List.length_map] using debit.append tail
    obtain ⟨entries, _, _⟩ := cert.issued.complete yes
    have spec := cert.verified.run.history
    have bal := cert.verified.balance
    obtain ⟨_, count, eq⟩ := Bootstrap.same_history spec hist (congrArg (List.map Entry.frame) entries)
    exact ⟨count, fun i hi => (live i hi).trans ((congrFun eq.symm i).trans (bal i).symm)⟩

#print axioms retirement
end FormLang.Architecture.ServiceResidentWitnessElf.Conform
