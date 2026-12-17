import FormLang.Architecture.ServiceResidentFulfillTurn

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

/-- Induct over the observed continuation, not a guessed bound on the
number of batches. The reference dialogue alone determines whether a
next port is possible. Its STOP is the last successful poll. -/
theorem session (path : Session ram x h f st d irq p xs dst) (fin : Final dst)
    (here : Current p u) (spec : Dialogue h u input output bs es w)
    (a : Supply st d irq p.io.reads p.io.rx (advance p.count ++ rounds h u bs) j) :
    ∃ t z, dst = .exit true t z ∧ t.reads = j := by
  induction path generalizing u input output bs es with
  | nil => exact fin.elim
  | last ready leg last =>
    cases spec with
    | stop => exact finish ready leg here a
    | turn ok _ =>
      obtain ⟨_,eq,_⟩ := next ready leg here ok a
      rw [eq] at last
      exact last.elim
  | more ready leg _ ih =>
    cases spec with
    | stop =>
      obtain ⟨_,_,eq,_⟩ := finish ready leg here a
      cases eq
    | turn ok rest =>
      obtain ⟨_,eq,port,supply⟩ := next ready leg here ok a
      cases eq
      exact ih fin port rest supply

#print axioms session

end FormLang.Architecture.ServiceResidentWitnessElf.Fulfill
