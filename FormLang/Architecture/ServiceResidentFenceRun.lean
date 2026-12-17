import FormLang.Architecture.ServiceResidentFenceSession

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
variable {xs : List Leg} {dst : Result} {p : Port} {u : Scrub.S}

/-- Anchor every field to the CPU at the observed first scheduler CALL.
There is no assumption about how many replies the receiver acknowledges. -/
structure Along (ram : BootByteWalk.Bytes) (origin : XSt) (h : Header) (f : Controller.Inputs)
    (st d : Status) (irq : Mask.Supply) (x : XSt) (rows : List Row) (out : End)
    (xs : List Leg) (dst : Result) : Prop where
  first : ∀ r ∈ rows, Checkpoint x r
  next : endOf x out
  legs : ∀ l ∈ xs, Segment ram origin h f st d irq x l
  finish : Endpoint x dst

theorem along (path : Bootstrap.Run ram origin ie st d irq q v h b s j t f rows out xs dst) :
    Along ram origin h f st d irq (machine v) rows out xs dst := by
  have fromCall := (loaded path.first.loaded).2.symm
  obtain ⟨last, all⟩ := batch path.first
  have link := end_lift fromCall last
  have first : ∀ r ∈ rows, Checkpoint (machine v) r := fun _ m => (all _ m).lift fromCall
  have run := path.first
  cases path.rest with
  | drained _ _ later =>
    obtain ⟨endAt, legs⟩ := session later
    exact ⟨first, link, fun _ mem => (legs _ mem).lift link, endAt.lift link⟩
  | refused => exact ⟨first, link, by simp, ⟨link, chain_last run.path⟩⟩

#print axioms along

end FormLang.Architecture.ServiceResidentWitnessElf.Fence
