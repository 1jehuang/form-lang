import FormLang.Architecture.ServiceResidentBootstrapSource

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

/-- A terminal active cut in the fixed 64-bit resident projection retains the
initial bank and the live first CALL from the same dispatch. -/
theorem attached {rs} (boot : Startup.Run ram cpu plan x)
    (run : Relay.execute x ie st d irq q = some (.active v,rs))
    (done : Relay.Terminal (.active v)) :
    ∃ h b s j y, Source ram x ie st d irq q v h b s j y := by
  obtain ⟨t,e,limit⟩ := (Relay.observed boot run done).time
  have state : Done.State.active v = Done.Bus.install (Nonce.Shared.traffic x q).1 t :=
    congrArg Prod.fst (Option.some.inj (run.symm.trans (limit.finish q rfl)))
  clear limit
  generalize time : ticks q = k at e
  cases e with
  | probe a o load =>
    exact ⟨_,_,_,_,_,source boot a o load time run (Done.State.active.inj state)⟩
  | prior _ out =>
    have eq := congrArg (Done.Bus.output x) state
    rw [Done.Bus.output_install, out] at eq
    contradiction
  | reject _ _ => contradiction

#print axioms attached

end FormLang.Architecture.ServiceResidentWitnessElf.Bootstrap
