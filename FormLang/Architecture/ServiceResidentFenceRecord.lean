import FormLang.Architecture.ServiceResidentFenceSample
import FormLang.Architecture.ServiceResidentFenceReach
import FormLang.Architecture.ServiceResidentFenceRun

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

/-- Occurrence order, not a lookup table keyed by owner. -/
def published (rows : List Row) (xs : List Leg) := rows ++ xs.flatMap Leg.rows

theorem record {row : Row} (path : Bootstrap.Run ram origin ie st d irq q v h b s j t f rows out xs dst) (hit : row ∈ published rows xs) :
    Checkpoint (machine v) row ∧ ∃ k u tail, Attempt ram origin h f st d k u tail row := by
  have c := along path
  rcases List.mem_append.mp hit with first | later
  · exact ⟨c.first row first, member path.first first⟩
  · obtain ⟨l, leg, atRow⟩ := List.mem_flatMap.mp later
    have a := c.legs l leg
    exact ⟨a.frames row atRow, local_row a.linked atRow⟩

theorem sample {row : Row} {mem : BootByteWalk.Bytes} (path : Bootstrap.Run ram origin ie st d irq q v h b s j t f rows out xs dst)
    (hit : row ∈ published rows xs) (seen : Sample ram origin ie st d irq row mem) :
    Alike (bytes (machine v)) mem := by
  obtain ⟨c, _, _, _, att⟩ := record path hit
  exact c.sample att seen

/-- Fold the ACKs over the actual initial bank, at the same two processors
that precede and follow the intake CALL. -/
def cursorOf (i n : Nat) (bank : Bank) (t v : S) (rows : List Row) :=
  rows.foldl Circulate.follow (some ⟨true,machine t,Repeat.channels v,
    Sys.KResident.bank (Repeat.snapshot i n bank).accounts⟩)

#print axioms record
#print axioms sample
#print axioms cursorOf

end FormLang.Architecture.ServiceResidentWitnessElf.Fence
