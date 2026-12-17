import FormLang.Architecture.ServiceResidentFenceReply
import FormLang.Architecture.ServiceResidentFenceScrub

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

variable {origin x : XSt} {ie : Bool} {st d : Status} {i r : Nat}

/-- Live projected bytes, including stores already issued during cleanup. -/
def response (q : Refusal.State) (y : Refusal.View) : BootByteWalk.Bytes :=
  match q with
  | .post (.scrub s z) => Scrub.ram (bytes (machine s)) z.stores
  | _ => bytes y.base

theorem wire_at {sent k left z y} (c : Refusal.Cut origin x ie st d i r sent k left z y) :
    Alike (bytes x) (response z y) := by
  have base := (exterior c.memory).byte
  cases z with
  | post t =>
    cases t with
    | scrub s u =>
      have seen := c.seen
      simp only [Refusal.view, Option.some.injEq] at seen
      subst y
      obtain ⟨j, _, pref, _⟩ := c.wipe
      simp only [response, pref.mem]
      exact base.trans (partial_wipe s u.stores.length)
    | _ => exact base
  | _ => exact base

#print axioms wire_at

end FormLang.Architecture.ServiceResidentWitnessElf.Fence
