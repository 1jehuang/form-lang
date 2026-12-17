import FormLang.Architecture.ServiceResidentFenceContract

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

theorem released {ok}
    (path : Bootstrap.Run ram origin ie st d irq q v h b s j t f rows out xs (.exit ok w u)) :
    Roundtrip.Erased ok w u :=
  path.safe

theorem final_image {ok}
    (path : Bootstrap.Run ram origin ie st d irq q v h b s j t f rows out xs (.exit ok w u)) :
    memory (.exit ok w u) = wipe resident (bytes (machine w)) := by
  have last : u = Done.last w ok := (along path).finish.finish
  simp only [last, memory, Done.last, Scrub.final, Scrub.result, Scrub.ram, List.reverse_reverse]
  rfl

#print axioms released
#print axioms final_image

end FormLang.Architecture.ServiceResidentWitnessElf.Fence
