import FormLang.Architecture.ServiceResidentRelayPaths
import FormLang.Architecture.ServiceResidentRelayEndpoint
import FormLang.Architecture.ServiceResidentRelayDistinct
import FormLang.Architecture.ServiceResidentRelayTerminal
import FormLang.Architecture.ServiceResidentRelayCausal
import FormLang.Architecture.ServiceResidentRelayDecline

namespace FormLang.Architecture.ServiceResidentWitnessElf.Relay
open Backend.X64
open ServicePilotWirePoll (Status)
open ServiceResidentWipe ServiceResidentBus
open Enroll (S machine)
open Done (State)
open Done.Bus (install memory merge)
open Enroll.Fabric (overlay)
variable {ram c plan x ie st d f q u rs}

/-- A terminal observation comes with its pre-overlay CPU cause and an
exact continuation law for every earlier mixed cut, not just this schedule. -/
structure Observed (ram : BootByteWalk.Bytes) (x : XSt) (ie : Bool) (st d : Status)
    (f : Mask.Supply) (q : List Pulse) (u : State) : Prop where
  time : ∃ t, End ram x ie st d f (ticks q) t ∧ Limit x ie st d f (ticks q) t
  result : ((∃ ok, Done.Bus.output x u = some (0xf4,Scrub.codeFor ok)) ∧
      memory u = wipe resident (Nonce.Shared.traffic x q).1 ∧ Cleared (memory u)) ∨
    (∃ h b s j y v, u = .active v ∧ Submit.Opening ram x h b st d s j ∧
      Submit.Loaded ram x h b st d s j y v)
  suffix : ∀ p, (run x ie st d f p u ≠ none ↔ ticks p = 0) ∧
    (ticks p = 0 → run x ie st d f p u = some (Done.Bus.merge
      (ServiceResidentDma.run resident (events p) (memory u)) u))

theorem observed (boot : Startup.Run ram c plan x) (r : execute x ie st d f q = some (u,rs))
    (done : Terminal u) : Observed ram x ie st d f q u := by
  rcases total boot ie st d f with always | ⟨_,_,stop⟩ | ⟨k,t,e,a⟩
  · obtain ⟨_,_,same,live⟩ := always q
    rw [r] at same
    cases same
    exact False.elim (live done)
  · exact False.elim ((stop q).2.2 _ _ r done)
  · have eq := (a.first q).mp ⟨_,_,r,done⟩
    subst k
    exact ⟨⟨t,e,a⟩,endpoint boot e r done,halted boot r done⟩

/-- Arbitrary UART and interrupt tapes. A failed wake is a blocked step,
not a completed cleanup. The events are serialized at instruction boundaries. -/
structure Contract (ram : BootByteWalk.Bytes) (x : XSt) : Prop where
  trajectory : ∀ ie st d f, Trajectory ram x ie st d f
  atCut : ∀ {ie st d f q u rs}, execute x ie st d f q = some (u,rs) →
    (∃ v, Cut ram x ie st d f q u rs v) ∧
    (Terminal u → Observed ram x ie st d f q u) ∧
    (Done.Bus.output x u ≠ none → Terminal u ∧ Cleared (memory u)) ∧
    ∀ alt data g, (∀ i, i < Done.reads u → alt i = st i) →
      (∀ i, i < Done.cursor u → data i = d i) → (∀ i, i ≤ Done.reads u → g i = f i) →
      execute x ie alt data g q = some (u,rs)
  order : ∀ ie st d f {q r}, ticks q = ticks r → events q = events r →
    execute x ie st d f q = execute x ie st d f r
  stable : ∀ {ie st d f q r u v rs ks}, execute x ie st d f q = some (u,rs) →
    execute x ie st d f r = some (v,ks) → Terminal u → Terminal v →
    ticks q = ticks r ∧ Done.Bus.output x u = Done.Bus.output x v ∧
      (∀ i, Written i → memory u i = memory v i) ∧ ∀ m, install m u = install m v

theorem contract (boot : Startup.Run ram c plan x) : Contract ram x := by
  refine ⟨total boot,?_,schedule boot,distinct boot⟩
  intro ie st d f q u rs r
  obtain ⟨v,a⟩ := cut boot r
  exact ⟨⟨v,a⟩,observed boot r,fun out => ⟨a.terminal_of_out out,(a.cleared boot out).2⟩,
    causal boot r⟩

#print axioms Observed
#print axioms observed
#print axioms Contract
#print axioms contract

end FormLang.Architecture.ServiceResidentWitnessElf.Relay
