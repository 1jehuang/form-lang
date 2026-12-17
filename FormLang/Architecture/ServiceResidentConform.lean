import FormLang.Architecture.ServiceResidentConformAgreement
import FormLang.Architecture.ServiceResidentConformForeign
import FormLang.Architecture.ServiceResidentConformMismatch
import FormLang.Architecture.ServiceResidentConformPrefixes
import FormLang.Architecture.ServiceResidentConformReport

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

/-- The finite test checks just the common RX bytes. If it fails there is
an in-range, first differing byte (mismatch); if it passes the report
covers the actual prefix, not all possibly unissued reservations. -/
theorem compare_run (r : Bootstrap.Run ram x ie st d irq q v h b s j y f rows out xs dst)
    (proof : Verified g old visits w fresh bs tape) :
    overlap d 0 (rx dst) tape.input = true ↔
      g = h ∧ Report ram x h f st d old visits w fresh bs tape (log rows xs) dst :=
  ⟨report r proof, fun p => overlap_iff.mpr p.2.evidence.compared⟩

/-- Check the private review once, before choosing a public run, controller
inputs, interrupt schedule or failure cut. This is a relation on supplied
snapshots, not authentication, durability or a promise of delivery. -/
def Checked (ram : BootByteWalk.Bytes) (x : XSt) : Prop :=
  ∀ {hdr initial g old visits w fresh},
    Sys.KResident.Review.start? hdr initial = some (g, old) →
    Sys.KResident.Review.Approved g g.start old visits w fresh →
    ∃ bs tape, Verified g old visits w fresh bs tape ∧
      ∀ {ie st d irq q v h b s j y f rows out xs dst},
        Bootstrap.Run ram x ie st d irq q v h b s j y f rows out xs dst →
        (overlap d 0 (rx dst) tape.input = true ↔
          g = h ∧ Report ram x h f st d old visits w fresh bs tape (log rows xs) dst)

theorem checked (ram : BootByteWalk.Bytes) (x : XSt) : Checked ram x := by
  intro hdr initial g old visits w fresh start ok
  obtain ⟨bs, tape, proof⟩ := ServiceResident.Grant.verify start ok
  refine ⟨bs, tape, proof, ?_⟩
  intro ie st d irq q v h b s j y f rows out xs dst r
  exact compare_run r proof

/-- Same startup and responsive progress contracts. The public/private
correspondence needs no UART or interrupt fairness premise. -/
theorem execute (ram : BootByteWalk.Bytes) (cpu : XSt) (plan : ServicePilotProbeBoot.Plan) :
    ∃ x, Startup.Run ram cpu plan x ∧ Bootstrap.Contract ram x ∧
      (∀ ie st d irq, Responsive.ResponsiveInput st irq → Responsive.Progress ram x ie st d irq) ∧
      Checked ram x := by
  obtain ⟨x, boot, contract, progress⟩ := Responsive.execute ram cpu plan
  exact ⟨x, boot, contract, progress, checked ram x⟩

#print axioms compare_run
#print axioms Checked
#print axioms checked
#print axioms execute

end FormLang.Architecture.ServiceResidentWitnessElf.Conform
