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

variable {origin x : XSt} {ie : Bool} {st : Status} {n i r k : Nat}

theorem writer_at {sent ph y left} (c : Notify.Slice origin x n ie st i r sent k left ph y) :
    Alike (bytes x) (notifyImage ph y) := by
  have base := (Outside.same c.memory).byte
  cases ph with
  | shared a =>
    cases a with
    | wire z =>
      cases z with
      | post t =>
        cases t with
        | scrub s u =>
          have seen : some (⟨s.reads, s.rx, s.sent, machine s⟩ : Refusal.View) = some y := c.seen
          cases Option.some.inj seen
          obtain ⟨j, _, pref, _⟩ := c.wipe
          simp only [notifyImage, response, pref.mem]
          exact base.trans (partial_wipe s u.stores.length)
        | _ => exact base
      | _ => exact base
    | _ => exact base
  | _ => exact base

#print axioms writer_at

end FormLang.Architecture.ServiceResidentWitnessElf.Fence
