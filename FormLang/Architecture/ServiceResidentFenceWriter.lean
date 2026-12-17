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

theorem sent {sent} (c : Notify.Finish origin x n st d i r sent k (.send s)) :
    Outside x (machine s) := by
  cases c with
  | sent h => exact Outside.same (congrArg (a₁ := s.base) (fun y : XSt => y.m.mem) h.base)

theorem broken {sent} (c : Notify.Finish origin x n st d i r sent k (Notify.post (.scrub s u))) :
    Outside x (machine s) := by
  cases c with
  | refused h a =>
    exact Outside.same ((a.return_mem (Nat.le_refl 9) a.body.run).trans
      (congrArg (fun y : XSt => y.m.mem) h.base))

#print axioms sent
#print axioms broken

end FormLang.Architecture.ServiceResidentWitnessElf.Fence
