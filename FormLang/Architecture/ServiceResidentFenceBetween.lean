import FormLang.Architecture.ServiceResidentFenceAdmit
import FormLang.Architecture.ServiceResidentFenceWriterCut
import FormLang.Architecture.ServiceResidentFenceIntakeCut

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

/-- RAM projections at execution prefixes between resident turns. -/
inductive Between (origin : XSt) (ie : Bool) (st d : Status) (irq : Mask.Supply) (p : Port) : BootByteWalk.Bytes → Prop where
  | writer {k left ph y}
      (slice : Notify.Slice origin p.cpu p.count ie st p.io.reads p.io.rx p.io.sent k left ph y) :
      Between origin ie st d irq p (notifyImage ph y)
  | mask {k s j t} (write : Roundtrip.Write origin p st d k (.send s))
      (path : Mask.Path st d irq j s t) : Between origin ie st d irq p (bytes (machine t))
  | reader {k s j left ph t} (write : Roundtrip.Write origin p st d k (.send s))
      (slice : Renew.Slice origin p.count ie st d irq s j left ph t) :
      Between origin ie st d irq p (notifyImage ph ⟨t.reads,t.rx,t.sent,machine t⟩)
  | refill {k m s j left ph t} (read : Admit origin st d irq p k m s)
      (slice : Refill.Slice origin ie st d s j left ph t) :
      Between origin ie st d irq p (notifyImage (Notify.post ph) ⟨t.reads,t.rx,t.sent,machine t⟩)

variable {origin : XSt} {ie : Bool} {st d : Status} {irq : Mask.Supply} {p : Port}

theorem between {mem} (c : Between origin ie st d irq p mem) : Alike (bytes p.cpu) mem := by
  cases c with
  | writer slice => exact writer_at slice
  | mask write path => exact ((sent write).trans (masked path)).byte
  | reader write slice => exact (sent write).byte.trans (reader_at slice)
  | refill read slice => exact (admitted read).byte.trans (refill_at slice)

#print axioms between

end FormLang.Architecture.ServiceResidentWitnessElf.Fence
