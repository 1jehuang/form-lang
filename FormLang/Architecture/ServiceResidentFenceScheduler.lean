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
open Sys.Kernel (CUR)
open Sys.KReady.X64 (addr)

variable {x y : XSt}

theorem scheduler (c : Scheduler.Frame x y) : Outside x y := by
  intro p off
  unfold reserved at off
  exact c.keep p (by unfold Scheduler.GP; omega) (by unfold Scheduler.Private; omega)

theorem scan (c : Advance.Keeps x y) : Outside x y := by
  intro p off
  unfold reserved at off
  apply c p (by unfold Scheduler.Private; omega)
  intro eq
  subst p
  exact off (by decide)

#print axioms scheduler
#print axioms scan

end FormLang.Architecture.ServiceResidentWitnessElf.Fence
