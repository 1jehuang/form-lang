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
variable {origin x y : XSt} {st d : Status} {i r k : Nat}

theorem exterior (c : Refusal.Exterior x y) : Outside x y := by
  intro p off
  apply c
  unfold reserved at off
  unfold Echo.Scratch
  omega

theorem exchange {last sent} (c : Refusal.Exchange origin x st d i r sent k last) :
    reply x last := by
  cases c with
  | short tx recov => exact Outside.same (recov.mem.trans tx.path.frame.2.2.1)
  | refused tx rx recov =>
    exact exterior fun p hp => (congrFun recov.mem p).trans
      ((rx.path.frame.2.2.1 p hp).trans (congrFun tx.path.frame.2.2.1 p))
  | accepted tx rx =>
    exact exterior fun p hp =>
      (rx.path.frame.2.2.1 p hp).trans (congrFun tx.path.frame.2.2.1 p)

#print axioms exterior
#print axioms exchange
end FormLang.Architecture.ServiceResidentWitnessElf.Fence
