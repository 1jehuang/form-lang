import FormLang.Architecture.ServiceResidentFenceChain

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

theorem member {row} (run : BatchRun ram origin h f i n bank s st d b j t v rows out)
    (mem : row ∈ rows) : ∃ k u tail, Attempt ram origin h f st d k u tail row := by
  obtain ⟨_, atRow⟩ := List.mem_iff_getElem?.mp mem
  obtain ⟨_, _, attempt⟩ := run.path.atIndex atRow
  exact ⟨_, _, _, attempt⟩

theorem local_row {row} (c : Turn ram origin h f st d irq p rows k m dst)
    (mem : row ∈ rows) : ∃ k u tail, Attempt ram origin h f st d k u tail row := by
  cases c with
  | served _ run _ => exact member run mem
  | broken | quiet | parked | stop | declined => simp at mem

#print axioms member
#print axioms local_row

end FormLang.Architecture.ServiceResidentWitnessElf.Fence
