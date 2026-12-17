import FormLang.Architecture.ServiceResidentFulfillExecute
import FormLang.Architecture.ServiceResidentFulfillFinite
import FormLang.Architecture.ServiceResidentFulfillWaking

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

/-- Both progress and agreement are about the same reference trace.
The status and wake conditions refer to its finite schedule, not to a
putative successful controller execution. -/
structure Guarantee (ram : BootByteWalk.Bytes) (x : XSt) (h : Header) (old : Book)
    (visits : List Exchange) (w : Sys.KResident.State) (fresh : Book)
    (bs : List Batch) (tape : Sys.KResident.Stream.Trace) : Prop where
  review : Verified h old visits w fresh bs tape
  ready : ∀ tail irq, Delivered ram x (fun _ => 0x21) (offered tape.input tail) irq
    (tape.input.length + tape.output.length) h old visits w fresh bs tape
  scheduled : ∀ {st irq j}, Walk st 0 (schedule h bs) j true (schedule h bs) →
    Wakes st irq 0 (schedule h bs) → ∀ tail,
    Delivered ram x st (offered tape.input tail) irq j h old visits w fresh bs tape ∧
    ∀ {ie q v g b s k y f rows out xs dst},
      Bootstrap.Run ram x ie st (offered tape.input tail) irq q v g b s k y f rows out xs dst →
      Final dst → h = g ∧ ∃ t z, dst = .exit true t z ∧
        Receipt ram x g f st (offered tape.input tail) j old visits w fresh bs tape (log rows xs) t z

theorem guarantee (boot : Startup.Run ram cpu plan x)
    (vfy : Verified h old visits w fresh bs tape) : Guarantee ram x h old visits w fresh bs tape := by
  refine ⟨vfy,fun tail irq => ?_,?_⟩
  · exact deliver boot vfy (supplied vfy (Traffic.immediate vfy.run) (immediate 0 _ irq))
  · intro st irq j poll wake tail
    have a := supplied (tail := tail) vfy poll wake
    exact ⟨deliver boot vfy a,fun r fin => complete boot vfy a r fin⟩

def Approved (ram : BootByteWalk.Bytes) (x : XSt) : Prop :=
  ∀ {hdr initial h old visits w fresh},
    Sys.KResident.Review.start? hdr initial = some (h,old) →
    Sys.KResident.Review.Approved h h.start old visits w fresh →
    ∃ bs tape, Guarantee ram x h old visits w fresh bs tape

/-- Fixed 64-bit projection. Neither private approval nor a successful
poll schedule constitutes a hardware or C reachability claim. -/
theorem execute (ram : BootByteWalk.Bytes) (cpu : XSt) (plan : ServicePilotProbeBoot.Plan) :
    ∃ x, Startup.Run ram cpu plan x ∧ Bootstrap.Contract ram x ∧
      (∀ ie st d irq, Responsive.ResponsiveInput st irq → Responsive.Progress ram x ie st d irq) ∧
      Conform.Checked ram x ∧ Approved ram x := by
  obtain ⟨x,boot,contract,progress,checked⟩ := Conform.execute ram cpu plan
  refine ⟨x,boot,contract,progress,checked,?_⟩
  intro hdr initial h old visits w fresh start ok
  obtain ⟨bs,tape,vfy⟩ := ServiceResident.Grant.verify start ok
  exact ⟨bs,tape,guarantee boot vfy⟩

#print axioms Guarantee
#print axioms guarantee
#print axioms Approved
#print axioms execute

end FormLang.Architecture.ServiceResidentWitnessElf.Fulfill
