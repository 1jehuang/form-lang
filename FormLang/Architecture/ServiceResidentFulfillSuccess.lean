import FormLang.Architecture.ServiceResidentFulfillSession
import FormLang.Architecture.ServiceResidentFulfillOrigin
import FormLang.Architecture.ServiceResidentFulfillSeal

namespace FormLang.Architecture.ServiceResidentWitnessElf.Fulfill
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
open ServiceResident.Grant (Verified offered)
open Sys.KResident.Review (Book Exchange view)
open ServiceResident.Raw (Follows)
open Traffic (Op Walk Poll schedule stream send receive exchange advance rounds)
open Circulate (BatchRun Chain)
open Roundtrip (Ready Admit Arrive)
variable {ram : BootByteWalk.Bytes} {cpu x : XSt} {plan : ServicePilotProbeBoot.Plan}
variable {ie : Bool} {st d tail : Status} {irq : Mask.Supply} {q : List Pulse}
variable {g h : Header} {b : Batch} {s y v t : S} {i j k l m n r lo hi : Nat}
variable {f : Controller.Inputs} {rows : List Row} {out : End}
variable {xs : List Leg} {dst : Result} {p a : Port} {z : Scrub.S}
variable {u w : Sys.KResident.State} {input output : List UInt8} {bs : List Batch} {es : List Entry}
variable {old fresh : Book} {visits : List Exchange}
variable {tape : Sys.KResident.Stream.Trace} {ops front rest : List Op}

/-- Every final continuation of the same supplied admission succeeds.
In particular this excludes the refusal branch of the first exchange;
the first CALL need not be assumed to drain. -/
theorem success (boot : Startup.Run ram cpu plan x)
    (vfy : Verified g old visits w fresh bs tape)
    (all : Supply st (offered tape.input tail) irq 0 0 (schedule g bs) j)
    (run : Bootstrap.Run ram x ie st (offered tape.input tail) irq q v h b s k y f rows out xs dst)
    (fin : Final dst) : ∃ t z, dst = .exit true t z ∧ t.reads = j := by
  obtain ⟨same,more,_,_,_,shape,spec⟩ := first_batch vfy run.src
  subst g bs
  have mask := run.src.opening.bp
  have a := origin boot run.src all
  unfold following at a
  have ok := run.src.opening.valid
  obtain ⟨_,want,rest⟩ := packet ok mask a
  obtain ⟨_,reads,rx⟩ := identify run.first.loaded want
  rw [← reads,← rx] at rest
  obtain ⟨l,code,io,eq,supply⟩ := batch run.first rfl rfl (fun _ _ => rfl) ok rest
  subst out
  cases run.rest with
  | drained hist agree path =>
    have here := initial run.first hist agree
    apply session path fin here spec
    rw [here.count]
    exact supply

#print axioms success

end FormLang.Architecture.ServiceResidentWitnessElf.Fulfill
