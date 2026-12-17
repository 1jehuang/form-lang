import FormLang.Architecture.ServiceResidentFenceTurn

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

/-- Only a real NEXT can introduce a subsequent turn. Retain the turn
itself so its waiting and submission prefixes can be inspected later. -/
structure Segment (ram : BootByteWalk.Bytes) (origin : XSt) (h : Header)
    (f : Controller.Inputs) (st d : Status) (irq : Mask.Supply) (x : XSt) (l : Leg) : Prop where
  linked : Turn ram origin h f st d irq l.start l.rows l.work l.mask l.result
  start : Outside x l.start.cpu
  finish : Endpoint x l.result
  frames : ∀ r ∈ l.rows, Checkpoint x r

variable {leg : Leg}

theorem Segment.lift (a : Outside x y) (p : Segment ram origin h f st d irq y leg) :
    Segment ram origin h f st d irq x leg :=
  ⟨p.linked, a.trans p.start, p.finish.lift a, fun r m => (p.frames r m).lift a⟩

theorem segment (c : Turn ram origin h f st d irq p rows k m dst) :
    Segment ram origin h f st d irq p.cpu ⟨p,rows,k,m,dst⟩ :=
  ⟨c, Outside.refl _, (turn c).1, (turn c).2⟩

theorem session (c : Session ram origin h f st d irq p xs dst) :
    Endpoint p.cpu dst ∧ ∀ l ∈ xs, Segment ram origin h f st d irq p.cpu l := by
  induction c with
  | nil => exact ⟨⟨Outside.refl _, trivial⟩, by simp⟩
  | last _ now _ =>
    have a := segment now
    exact ⟨a.finish, fun l mem => (List.mem_singleton.mp mem).symm ▸ a⟩
  | more _ now _ ih =>
    have a := segment now
    refine ⟨ih.1.lift a.finish.base, fun l mem => ?_⟩
    rcases List.mem_cons.mp mem with eq | tail
    · exact eq.symm ▸ a
    · exact (ih.2 l tail).lift a.finish.base

#print axioms Segment.lift
#print axioms segment
#print axioms session

end FormLang.Architecture.ServiceResidentWitnessElf.Fence
