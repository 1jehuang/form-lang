import FormLang.Architecture.ServiceResidentRoundtrip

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

/-- The fixed resident projection starts packet submission with an inactive token. -/
theorem inactive {ram cpu plan x ie st d irq q s h} (boot : Startup.Run ram cpu plan x)
    (a : Submit.Dispatch ram x ie st d irq q s h) : s.base.m.mem 0x109000 = 0 := by
  cases Done.Bus.reached boot a.launch.trace.actual with
  | active b run _ _ =>
    exact ((b.path run).effect.1 _ (by unfold Mask.Away; decide)).trans b.start.held.idle

#print axioms inactive

end FormLang.Architecture.ServiceResidentWitnessElf.Bootstrap
