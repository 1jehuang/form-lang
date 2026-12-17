import FormLang.Architecture.ServiceResidentBootstrapEarly
import FormLang.Architecture.ServiceResidentBootstrapOverlay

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
variable {ram : BootByteWalk.Bytes} {cpu x : XSt} {plan : ServicePilotProbeBoot.Plan}
variable {ie : Bool} {st d : Status} {irq : Mask.Supply} {q : List Pulse}
variable {h : Header} {b : Batch} {s y v : S} {j n : Nat}

private theorem control {u} (boot : Startup.Run ram cpu plan x)
    (p : Relay.At x ie st d irq u) (sent : Done.Bus.output x u ≠ none) :
    ∃ z ok, cleaner x u = some z ∧ CleanCPU ok z := by
  cases p with
  | front path _ => exact early boot (Done.Bus.reached boot path) sent
  | row | back => exact False.elim (sent rfl)
  | wipe r => exact early boot r sent

/-- At *any* observed OUT of the initial relay, not just at a requested
stopping time, the same state carries the erased memory, final flags and
all sixteen required registers. Checked external actions need not stop. -/
theorem released {u rs} (boot : Startup.Run ram cpu plan x)
    (r : Relay.execute x ie st d irq q = some (u,rs))
    (sent : Done.Bus.output x u ≠ none) : Released x q u := by
  obtain ⟨_,p⟩ := Relay.cut boot r
  obtain ⟨image,clear⟩ := p.cleared boot sent
  refine ⟨?_,image,clear⟩
  rw [p.state.state,Done.Bus.output_install] at sent
  obtain ⟨z,ok,eq,live⟩ := control boot p.phase sent
  have seen : cleaner x u = some z := by rw [p.state.state,cleaner_install,eq]
  refine ⟨z,ok,seen,live,?_⟩
  rw [output_eq,seen,Option.bind_some]
  exact live.1

#print axioms released

end FormLang.Architecture.ServiceResidentWitnessElf.Bootstrap
