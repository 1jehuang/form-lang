import FormLang.Architecture.ServiceResidentFenceWireCut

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
/-- A shared view holds the *source* across scrub steps. Replay exactly
the stores already executed in either scrubber before inspecting bytes. -/
def notifyImage (ph : Notify.Phase) (y : Refusal.View) : BootByteWalk.Bytes :=
  match ph with
  | .shared (.wire q) => response q y
  | _ => bytes y.base

def repeatImage (ph : Repeat.Phase) (y : Refusal.View) : BootByteWalk.Bytes :=
  match ph with
  | .prior q => notifyImage (Refill.phase q) y
  | .failed q => response q y
  | _ => bytes y.base

#print axioms notifyImage
#print axioms repeatImage

end FormLang.Architecture.ServiceResidentWitnessElf.Fence
