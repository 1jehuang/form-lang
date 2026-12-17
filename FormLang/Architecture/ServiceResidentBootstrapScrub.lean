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

theorem completed {w ie z} (p : Done.Bus.Clearing w ie z) (sent : z.out ≠ none) :
    ∃ ok, CleanCPU ok z := by
  obtain ⟨ok, mapped⟩ := p.mapped
  obtain ⟨k, prefixRun⟩ := p.part
  have run := mapped.steps ie
  rw [((run.exact k z sent).mp prefixRun).2]
  exact ⟨ok, run.output.2⟩

#print axioms completed

end FormLang.Architecture.ServiceResidentWitnessElf.Bootstrap
