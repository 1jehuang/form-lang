import FormLang.Architecture.ServiceResidentBootstrapExit

namespace FormLang.Architecture.ServiceResidentWitnessElf.Bootstrap
open Backend.X64
open ServicePilotWirePoll (Status)
open Enroll (S machine)
open Packet (Code)
open Sys.KService (Bank)
open Sys.KResident (Header Batch Entry State play Store History play_history)
open Sys.KReady.Progress (Call Round Drain Fragment Invocation drain_play maskFlag)
open ServicePilotRecurring (counter)
open ServicePilotLiveDecode (bytes)
open Sys.KService (Request)
open Sys.KServiceSession (Frame)
open Repeat (Channels)
open Resume (Work Report)
open Circulate (Boundary Credit BatchRun Row End invoice)
open ServiceResidentWipe
open Roundtrip (Port Ready Turn Session Safe Final records Leg)
open ServiceResidentBus (Pulse ticks)
open Enroll.Fabric (overlay)
open Roundtrip (Result)

theorem cleaner_install (x : XSt) (m : BootByteWalk.Bytes) (u : Done.State) :
    cleaner x (Done.Bus.install m u) = cleaner x u := by
  cases u with
  | active | scrub => rfl
  | before v =>
    cases v with
    | header | refusal => rfl
    | prior v =>
      cases v with
      | intake | refusal => rfl
      | prior v => cases v <;> rfl

theorem output_eq (x : XSt) (u : Done.State) :
    Done.Bus.output x u = (cleaner x u).bind (fun z => z.out) := by
  cases u with
  | active | scrub => rfl
  | before v =>
    simp only [Done.Bus.output, cleaner]
    cases v.cleaned x <;> rfl

#print axioms cleaner_install
#print axioms output_eq

end FormLang.Architecture.ServiceResidentWitnessElf.Bootstrap
