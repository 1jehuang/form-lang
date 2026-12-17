import FormLang.Architecture.ServiceResidentFenceObserve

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

theorem reader_at {ph left} (c : Renew.Slice origin n ie st d irq s k left ph t) :
    Alike (bytes (machine s)) (notifyImage ph ⟨t.reads,t.rx,t.sent,machine t⟩) := by
  refine Alike.trans (Outside.byte (y := machine t) ?_) (Fence.image c.seen c.wipe)
  intro p off
  apply c.memory p
  unfold reserved at off
  unfold Mask.Away
  omega

theorem refill_at {ph left} (c : Refill.Slice origin ie st d s k left ph t) :
    Alike (bytes (machine s)) (notifyImage (Notify.post ph) ⟨t.reads,t.rx,t.sent,machine t⟩) := by
  refine Alike.trans (Outside.byte (y := machine t) ?_) (Fence.image c.seen c.wipe)
  intro p off
  apply c.memory p
  unfold reserved at off
  unfold Submit.Away
  omega

#print axioms reader_at
#print axioms refill_at

end FormLang.Architecture.ServiceResidentWitnessElf.Fence
