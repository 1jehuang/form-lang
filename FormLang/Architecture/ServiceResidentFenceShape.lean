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
variable {xs : List Leg} {dst : Result} {p : Port} {u : Scrub.S}

theorem break_last {sent}
    (c : Notify.Finish origin x n st d i r sent k (Notify.post (.scrub s u))) :
    u = Done.last s false := by
  cases c
  rfl

theorem exchange_last {sent}
    (c : Refusal.Exchange origin x st d i r sent k (.post (.scrub s u))) :
    u = Done.last s false := by
  cases c <;> rfl

theorem chain_last
    (c : Chain ram origin h f st d n bank es first x io rows (.refused (.post (.scrub s u)))) :
    u = Done.last s false := by
  generalize eq : End.refused (.post (.scrub s u)) = out at c
  induction c with
  | done | full => cases eq
  | refused a _ =>
    cases eq
    exact exchange_last a.exchange
  | more _ _ ih => exact ih eq

#print axioms break_last
#print axioms exchange_last
#print axioms chain_last

end FormLang.Architecture.ServiceResidentWitnessElf.Fence
