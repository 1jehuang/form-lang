import FormLang.Architecture.ServiceResidentFenceImage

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

theorem image {left ph y} (seen : Notify.snapshot ph = some y) (wipe : Renew.cleanup left ph) :
    Alike (bytes y.base) (notifyImage ph y) := by
  cases ph with
  | send => exact fun _ _ => rfl
  | shared p =>
    cases p with
    | scan => exact fun _ _ => rfl
    | wire z =>
      cases z with
      | post w =>
        cases w with
        | scrub src t =>
          obtain ⟨_, _, _, pref, _⟩ := wipe
          simp only [Notify.snapshot, Advance.snapshot, Refusal.view, Option.some.injEq] at seen
          subst y
          simp only [notifyImage, response, pref.mem]
          exact partial_wipe src t.stores.length
        | _ => exact fun _ _ => rfl
      | _ => exact fun _ _ => rfl

#print axioms image

end FormLang.Architecture.ServiceResidentWitnessElf.Fence
