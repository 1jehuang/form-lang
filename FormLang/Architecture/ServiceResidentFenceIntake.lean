import FormLang.Architecture.ServiceResidentFenceRegion

namespace FormLang.Architecture.ServiceResidentWitnessElf.Fence
open Backend.X64
open Enroll (S machine)
open Sys.KResident (Header Batch Entry)
open Sys.KService (Bank)
open Sys.KServiceSession (Frame)
open ServicePilotWirePoll (Status)
open ServicePilotLiveDecode (bytes)
open ServiceResidentDma (reserved)
open ServiceResidentBus (Pulse ticks)
open ServiceResidentWipe
open Circulate (Row End Boundary BatchRun Attempt Chain)
open Roundtrip (Port Turn Session Leg Result Admit Arrive)
open Repeat (Channels)
open Resume (Work Report)
variable {ram : BootByteWalk.Bytes} {cpu origin x y z : XSt} {plan : ServicePilotProbeBoot.Plan}
variable {ie : Bool} {st d : Status} {irq : Mask.Supply} {q : List Pulse}
variable {h : Header} {b : Batch} {s t v w : S} {i j k l m n r nonce : Nat}
variable {f : Controller.Inputs} {bank : Bank} {e : Entry} {es : List Entry} {a : Report}
variable {rows : List Row} {out : End} {io : Channels} {first : Bool}

theorem submitted (c : Submit.Trail st d k s t) : Outside (machine s) (machine t) := by
  intro p off
  apply c.keep p
  unfold reserved at off
  unfold Submit.Away
  omega

theorem loaded (c : Refill.Loaded ram origin h i n bank s st d b k t v) :
    Outside (machine s) (machine t) ∧ Outside (machine s) (machine v) :=
  ⟨submitted c.scan.front, submitted c.scan.path.path⟩

theorem rejected (c : Submit.Rejected ram origin h st d s k t v) :
    Outside (machine s) (machine t) ∧ Outside (machine s) (machine v) := by
  have first := submitted c.path.path
  exact ⟨first, first.trans (Outside.same c.mem)⟩

#print axioms submitted
#print axioms loaded
#print axioms rejected

end FormLang.Architecture.ServiceResidentWitnessElf.Fence
