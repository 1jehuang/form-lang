import FormLang.Architecture.ServiceResidentRelayFactor
import FormLang.Architecture.ServiceResidentRelayFirst
import FormLang.Architecture.ServiceResidentRelayAppend

namespace FormLang.Architecture.ServiceResidentWitnessElf.Relay
open Backend.X64
open ServicePilotWirePoll (Status)
open ServiceResidentWipe ServiceResidentBus
open Enroll (S machine)
open Done (State)
open Done.Bus (install memory merge)
open Enroll.Fabric (overlay)

/-- After a terminal relay prefix only device pulses can continue. -/
theorem halted {ram c plan x ie st d f q u rs} (boot : Startup.Run ram c plan x)
    (r : execute x ie st d f q = some (u,rs)) (done : Terminal u) (p : List Pulse) :
    (Relay.run x ie st d f p u ≠ none ↔ ticks p = 0) ∧
    (ticks p = 0 → Relay.run x ie st d f p u = some (Done.Bus.merge
      (ServiceResidentDma.run resident (events p) (memory u)) u)) := by
  obtain ⟨v,a⟩ := cut boot r
  have io (z : ticks p = 0) : Relay.run x ie st d f p u = some (Done.Bus.merge
      (ServiceResidentDma.run resident (events p) (memory u)) u) := by
    have full : execute x ie st d f (q ++ p) = some
        (Done.Bus.merge (Nonce.Shared.traffic x (q ++ p)) v) := by
      rw [factor boot, ticks_append, z, Nat.add_zero, a.path]; rfl
    obtain ⟨w,b⟩ := cut boot full
    have path := b.path
    rw [ticks_append, z, Nat.add_zero, a.path] at path
    cases Option.some.inj path
    obtain ⟨more,tail,log⟩ := continued r full
    have replay := b.state.exactRun
    rw [events_append, ServiceResidentDma.run_append, a.state.exactRun] at replay
    obtain ⟨mem,replies⟩ := Prod.mk.inj replay
    have same := List.append_cancel_left (replies.trans log.symm)
    rw [tail, Done.Bus.merge, mem, same, a.state.state, Done.Bus.twice,
      (a.phase.view boot).2.1, Done.Bus.absorb]
  refine ⟨⟨?_, fun z => by rw [io z]; simp⟩, io⟩
  intro h
  apply Decidable.byContradiction
  intro nz
  have past : launch x ie st d f (ticks q + ticks p) = none :=
    (first a.path (a.done.mp done)).2.1 _ (Nat.lt_add_of_pos_right (Nat.pos_of_ne_zero nz))
  have blocked := factor boot ie st d f (q ++ p)
  rw [ticks_append, past] at blocked
  unfold execute at blocked r
  rw [Relay.join, r] at blocked
  cases e : Relay.run x ie st d f p u with
  | none => exact h e
  | some y => simp [e] at blocked

#print axioms halted
end FormLang.Architecture.ServiceResidentWitnessElf.Relay
