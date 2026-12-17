import FormLang.Architecture.ServiceResidentBootstrapScrub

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

private theorem refusalCPU {w z} (a : Nonce.Wiping w ie z) (sent : z.out ≠ none) :
    ∃ ok, CleanCPU ok z :=
  completed (w := w) (ie := ie) ⟨⟨false, a.map⟩, a.part⟩ sent

theorem early {u} (boot : Startup.Run ram cpu plan x) (path : Done.Bus.Reached x ie st d irq u)
    (sent : Done.Bus.output x u ≠ none) : ∃ z ok, cleaner x u = some z ∧ CleanCPU ok z := by
  cases path with
  | active => exact False.elim (sent rfl)
  | scrub _ a => obtain ⟨ok, clean⟩ := completed a sent; exact ⟨_, ok, rfl, clean⟩
  | before p =>
    cases Enroll.Fabric.reached boot p with
    | header => exact False.elim (sent rfl)
    | refusal _ a => obtain ⟨ok, clean⟩ := refusalCPU a sent; exact ⟨_, ok, rfl, clean⟩
    | prior _ r =>
      cases r with
      | setup | serial | intake => exact False.elim (sent rfl)
      | scrub _ a | refusal _ _ _ a => obtain ⟨ok, clean⟩ := refusalCPU a sent; exact ⟨_, ok, rfl, clean⟩

#print axioms early

end FormLang.Architecture.ServiceResidentWitnessElf.Bootstrap
