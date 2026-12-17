import FormLang.Architecture.ServiceResidentFenceBetween
import FormLang.Architecture.ServiceResidentFenceLast
import FormLang.Architecture.ServiceResidentFenceRecord
import FormLang.Architecture.ServiceResidentFenceTail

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
/-- Byte images exposed by the service after the first admitted CALL.
A terminal wire error is already covered by its exchange. Only an actual
cursor can enter the tail; in particular there is no selector after a
failed ACK. A port can be sampled during the wait for a subsequent turn. -/
inductive Cut (ram : BootByteWalk.Bytes) (origin : XSt) (ie : Bool) (st d : Status)
    (irq : Mask.Supply) (h : Header) (f : Controller.Inputs) (v t : S)
    (rows : List Row) (out : End) (xs : List Leg) (dst : Result) : BootByteWalk.Bytes → Prop where
  | call : Cut ram origin ie st d irq h f v t rows out xs dst (bytes (machine v))
  | published {row mem} (hit : row ∈ Fence.published rows xs)
      (point : Sample ram origin ie st d irq row mem) :
      Cut ram origin ie st d irq h f v t rows out xs dst mem
  | firstTail {l k mem} (link : cursorOf 15 0 (Sys.KResident.bank h.accounts) t v rows = some l)
      (point : Tail origin ie st d irq l out k mem) :
      Cut ram origin ie st d irq h f v t rows out xs dst mem
  | port {a mem} (hit : a ∈ xs) (point : Between origin ie st d irq a.start mem) :
      Cut ram origin ie st d irq h f v t rows out xs dst mem
  | laterTail {a k m s b j w z last l n mem} (hit : a ∈ xs)
      (input : Admit origin st d irq a.start k m s)
      (live : BatchRun ram origin h f a.start.index a.start.count a.start.bank s st d b j w z a.rows last)
      (link : cursorOf a.start.index a.start.count a.start.bank w z a.rows = some l)
      (point : Tail origin ie st d irq l last n mem) :
      Cut ram origin ie st d irq h f v t rows out xs dst mem
  | turn {a} (hit : a ∈ xs) : Cut ram origin ie st d irq h f v t rows out xs dst (memory a.result)
  | waiting {p mem} (atPort : dst = .next p) (point : Between origin ie st d irq p mem) :
      Cut ram origin ie st d irq h f v t rows out xs dst mem
  | finish : Cut ram origin ie st d irq h f v t rows out xs dst (memory dst)

variable {ram : BootByteWalk.Bytes} {cpu origin x y z : XSt} {plan : ServicePilotProbeBoot.Plan}
variable {ie : Bool} {st d : Status} {irq : Mask.Supply} {q : List Pulse}
variable {h : Header} {b : Batch} {s t v w : S} {i j k l m n r nonce : Nat}
variable {f : Controller.Inputs} {bank : Bank} {e : Entry} {es : List Entry} {a : Report}
variable {rows : List Row} {out : End} {io : Channels} {first : Bool}
variable {xs : List Leg} {dst : Result} {p : Port} {u : Scrub.S}

theorem frame {mem} (path : Bootstrap.Run ram origin ie st d irq q v h b s j t f rows out xs dst)
    (seen : Cut ram origin ie st d irq h f v t rows out xs dst mem) : Alike (bytes (machine v)) mem := by
  have c := along path
  cases seen with
  | call => exact fun _ _ => rfl
  | published hit point => exact sample path hit point
  | firstTail link point =>
    have start := (loaded path.first.loaded).2.symm
    exact (start.trans (batch_cursor path.first link)).byte.trans (tail point)
  | port hit point => exact (c.legs _ hit).start.byte.trans (between point)
  | laterTail hit input live link point =>
    have start := (c.legs _ hit).start.trans (admitted input)
    exact (start.trans (batch_cursor live link)).byte.trans (tail point)
  | turn hit => exact (c.legs _ hit).finish.actual
  | waiting atPort point =>
    subst dst
    exact c.finish.base.byte.trans (between point)
  | finish => exact c.finish.actual

#print axioms Cut
#print axioms frame

end FormLang.Architecture.ServiceResidentWitnessElf.Fence
