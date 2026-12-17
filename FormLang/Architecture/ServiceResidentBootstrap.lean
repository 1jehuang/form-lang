import FormLang.Architecture.ServiceResidentBootstrapAccounts
import FormLang.Architecture.ServiceResidentBootstrapBudget
import FormLang.Architecture.ServiceResidentBootstrapCut
import FormLang.Architecture.ServiceResidentBootstrapIsolate
import FormLang.Architecture.ServiceResidentBootstrapLocated
import FormLang.Architecture.ServiceResidentBootstrapParse
import FormLang.Architecture.ServiceResidentBootstrapReference
import FormLang.Architecture.ServiceResidentBootstrapTimer
import FormLang.Architecture.ServiceResidentBootstrapTranscript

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
/-- From the boot witness, handle every initial pulse sequence with the actual
UART and interrupt supplies. For successful admission, continue that CALL
with the same CPU and cursors. The cut index is a projected work charge,
not a physical clock. Exterior pulses are modeled up to the initial handoff;
this does not establish arbitrary concurrent DMA during later service. -/
structure Contract (ram : BootByteWalk.Bytes) (x : XSt) : Prop where
  relay : Relay.Contract ram x
  trajectory : ∀ ie st d irq, Trajectory ram x ie st d irq
  stopped : ∀ {ie st d irq q u rs}, Relay.execute x ie st d irq q = some (u,rs) →
    Relay.Terminal u → Endpoint ram x ie st d irq q u
  release : ∀ {ie st d irq q u rs}, Relay.execute x ie st d irq q = some (u,rs) →
    Done.Bus.output x u ≠ none → Released x q u
  everyCut : ∀ {ie st d irq q v h b s j y f rows out xs dst rs},
    Run ram x ie st d irq q v h b s j y f rows out xs dst →
    Relay.execute x ie st d irq q = some (.active v,rs) →
    ∀ k ≤ cost q rows out xs, View ram x ie st d irq q rs v h b s j y f rows out xs dst k

theorem contract {ram cpu plan x} (boot : Startup.Run ram cpu plan x) : Contract ram x := by
  refine ⟨Relay.contract boot,total boot,?_,?_,?_⟩
  · intro ie st d irq q u rs r done
    exact endpoint boot r done
  · intro ie st d irq q u rs r sent
    exact released boot r sent
  · intro ie st d irq q v h b s j y f rows out xs dst rs r actual k le
    exact r.cut boot actual le

theorem execute (ram : BootByteWalk.Bytes) (cpu : XSt) (plan : ServicePilotProbeBoot.Plan) :
    ∃ x, Startup.Run ram cpu plan x ∧ Contract ram x := by
  obtain ⟨x,boot⟩ := Startup.boot ram cpu plan
  exact ⟨x,boot,contract boot⟩

#print axioms Contract
#print axioms contract
#print axioms execute

end FormLang.Architecture.ServiceResidentWitnessElf.Bootstrap
