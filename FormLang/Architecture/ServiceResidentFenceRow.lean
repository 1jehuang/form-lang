import FormLang.Architecture.ServiceResidentFenceWork
import FormLang.Architecture.ServiceResidentFenceScheduler
import FormLang.Architecture.ServiceResidentFenceReply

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

theorem reply_lift {last} (h : Outside x y) (e : reply y last) : reply x last := by
  cases last with
  | ack => exact h.trans e
  | post u => cases u <;> first | exact h.trans e | exact e
  | send | fault => exact e

theorem end_lift (h : Outside x y) (e : endOf y out) : endOf x out := by
  cases out with
  | next | full => exact h.trans e
  | refused => exact reply_lift h e

/-- A publication is recorded even if the reply fails. The retained input
on that branch is the base of the wipe, not its final byte image. -/
structure Checkpoint (x : XSt) (r : Row) : Prop where
  entry : Outside x r.input
  selected : Outside x r.sel
  service : Protected x r.report
  wire : reply x r.last

variable {row : Row}

theorem Checkpoint.lift (h : Outside x y) (c : Checkpoint y row) : Checkpoint x row :=
  ⟨h.trans c.entry, h.trans c.selected, c.service.lift h, reply_lift h c.wire⟩

theorem posted (a : Attempt ram origin h f st d n bank es row) : Checkpoint row.input row := by
  have sel := scheduler a.scan.pick.frame
  have c := (work a.job).lift sel
  exact ⟨Outside.refl _, sel, c, reply_lift c.pub (exchange a.exchange)⟩

#print axioms reply_lift
#print axioms end_lift
#print axioms Checkpoint.lift
#print axioms posted

end FormLang.Architecture.ServiceResidentWitnessElf.Fence
