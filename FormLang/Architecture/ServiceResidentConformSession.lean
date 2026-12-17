import FormLang.Architecture.ServiceResidentConformContinue
import FormLang.Architecture.ServiceResidentConformTranscript
import FormLang.Architecture.ServiceResidentConformAppend
import FormLang.Architecture.ServiceResidentConformLast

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

/-- Follow only admitted turns. Refusal and exhaustion do not require a
successful ACK, an artificial STOP, or agreement past the actual RX cut. -/
theorem aligned (s : Session ram x h f st d irq p xs dst)
    (port : AtPort p u) (spec : Dialogue h u input output bs es w)
    (same : Agrees d p.io.rx (rx dst) input) :
    Aligned h p input output es (Roundtrip.records xs) dst := by
  induction s generalizing u input output bs es with
  | nil =>
    refine ⟨⟨⟨_,rfl⟩, ?_⟩, ?_⟩ <;> intros <;> contradiction
  | last _ leg last =>
    simpa only [Roundtrip.records, List.flatMap_cons, Leg.entries, List.flatMap_nil,
      List.append_nil] using final_turn leg last port spec same
  | more _ leg rest ih =>
    obtain ⟨b,next,sent,tail,later,rfl,rfl,rfl,rfl,dialogue,step⟩ :=
      move leg port spec (session_rx rest) same
    have more := ih step.port dialogue step.rest
    exact ⟨step.matches more, fun yes eq => Moved.join_sent leg step more yes eq⟩

#print axioms aligned

end FormLang.Architecture.ServiceResidentWitnessElf.Conform
