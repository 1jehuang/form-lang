import FormLang.Architecture.ServiceResidentBootstrapRelease
import FormLang.Architecture.ServiceResidentBootstrapClosed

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
/-- An observed stopping point of the initial pulse machine either
already emitted OUT, or is exactly the live first scheduler CALL.
Only the latter continues. The service driver is quantified *after* the
unique parser result; it cannot choose the header or the first batch. -/
def Endpoint (ram : BootByteWalk.Bytes) (x : XSt) (ie : Bool) (st d : Status)
    (irq : Mask.Supply) (q : List Pulse) (u : Done.State) : Prop :=
  Released x q u ∨
    ∃ v h b s j y, u = .active v ∧ Source ram x ie st d irq q v h b s j y ∧
      ∀ f, ∃ rows out xs dst, Run ram x ie st d irq q v h b s j y f rows out xs dst ∧
        Final dst ∧ Safe ram x h st d irq dst ∧ xs.length < 2^64

variable {ram : BootByteWalk.Bytes} {cpu x : XSt} {plan : ServicePilotProbeBoot.Plan}
variable {ie : Bool} {st d : Status} {irq : Mask.Supply} {q : List Pulse}
variable {h : Header} {b : Batch} {s y v : S} {j n : Nat}

theorem endpoint {u rs} (boot : Startup.Run ram cpu plan x)
    (actual : Relay.execute x ie st d irq q = some (u,rs))
    (done : Relay.Terminal u) : Endpoint ram x ie st d irq q u := by
  rcases (Relay.observed boot actual done).result with ⟨⟨_,sent⟩,_⟩ | ⟨_,_,_,_,_,_,rfl,_⟩
  · exact .inl (released boot actual (by rw [sent]; simp))
  obtain ⟨_,_,_,_,_,src,rest⟩ := continue_at boot actual done
  exact .inr ⟨_,_,_,_,_,_,rfl,src,rest⟩

/-- Complete behavior for arbitrary UART status, byte and idle interrupt
tapes, starting with the armed resident. Even the exterior pulse list need
not be chosen until the unique CPU tick frontier has been determined.
The idle cases are not failures and do not imply any timer guarantee. -/
def Trajectory (ram : BootByteWalk.Bytes) (x : XSt) (ie : Bool) (st d : Status)
    (irq : Mask.Supply) : Prop :=
  (∀ q, ∃ u rs, Relay.execute x ie st d irq q = some (u,rs) ∧ ¬Relay.Terminal u) ∨
  (∃ k v, ∀ q, (Relay.execute x ie st d irq q ≠ none ↔ ticks q ≤ k) ∧
    (ticks q = k → Relay.execute x ie st d irq q = some (Done.Bus.merge
      (Nonce.Shared.traffic x q) (.active v))) ∧
    ∀ u rs, Relay.execute x ie st d irq q = some (u,rs) → ¬Relay.Terminal u) ∨
  ∃ k t, Relay.End ram x ie st d irq k t ∧ Relay.Limit x ie st d irq k t ∧
    ∀ q, ticks q = k → ∃ u rs, Relay.execute x ie st d irq q = some (u,rs) ∧
      Relay.Terminal u ∧ Endpoint ram x ie st d irq q u

theorem total (boot : Startup.Run ram cpu plan x) (ie : Bool) (st d : Status)
    (irq : Mask.Supply) : Trajectory ram x ie st d irq := by
  rcases Relay.total boot ie st d irq with quiet | parked | ⟨k,t,path,limit⟩
  · exact .inl quiet
  · exact .inr (.inl parked)
  refine .inr (.inr ⟨k,t,path,limit,?_⟩)
  intro q time
  obtain ⟨u,rs,actual,done⟩ := (limit.first q).mpr time
  exact ⟨u,rs,actual,done,endpoint boot actual done⟩

#print axioms Endpoint
#print axioms endpoint
#print axioms Trajectory
#print axioms total

end FormLang.Architecture.ServiceResidentWitnessElf.Bootstrap
