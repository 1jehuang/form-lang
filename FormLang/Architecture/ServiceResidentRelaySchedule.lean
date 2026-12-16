import FormLang.Architecture.ServiceResidentRelayDefs

namespace FormLang.Architecture.ServiceResidentWitnessElf.Relay
open Backend.X64
open ServicePilotWirePoll (Status)
open ServiceResidentWipe ServiceResidentBus
open Enroll (S machine)
open Done (State)
open Done.Bus (install memory merge)
open Enroll.Fabric (overlay)

private theorem prepend (e : ServiceResidentDma.Event) (q : List Pulse) (m : BootByteWalk.Bytes)
    (r : Option State) :
    let a := ServiceResidentDma.run resident [e] m
    let z := ServiceResidentDma.run resident (events q) a.1
    (do let (u,l) ← r.map (Done.Bus.merge z); pure (u,a.2 ++ l)) =
      r.map (Done.Bus.merge (ServiceResidentDma.run resident (events (.io e :: q)) m)) := by
  change _ = r.map (Done.Bus.merge (ServiceResidentDma.run resident ([e] ++ events q) m))
  rw [ServiceResidentDma.run_append]
  cases r <;> rfl

/-- Factor arbitrary pulse schedules on the resident projection, preserving
both failed CPU steps and the order of device replies. -/
theorem evolve {x ie st d f} (I : State → Prop)
    (next : ∀ {v u}, I v → step x ie st d f v = some u → I u)
    (law : ∀ {v}, I v → ∀ m, step x ie st d f (install m v) =
      (step x ie st d f v).map (install m))
    (mem : ∀ {v}, I v → ∀ m, memory (install m v) = Nonce.Shared.blend (memory v) m)
    {v} (a : I v) {m : BootByteWalk.Bytes} (h : ServiceResidentPages.Ready resident m)
    (q : List Pulse) : run x ie st d f q (install m v) = (cpu x ie st d f (ticks q) v).map
      (Done.Bus.merge (ServiceResidentDma.run resident (events q) m)) := by
  induction q generalizing v m with
  | nil => rfl
  | cons p q ih =>
    cases p with
    | cpu =>
      rw [run, law a, ticks, events, cpu]
      cases s : step x ie st d f v with
      | none => rfl
      | some u => exact ih (next a s) h
    | io e =>
      have live := (ServiceResidentDma.history h [e]).1
      rw [run, mem a, Nonce.Shared.commute _ h, ticks]
      dsimp only
      rw [Done.Bus.twice, Done.Bus.absorb, ih a live]
      exact prepend e q m _

#print axioms evolve

end FormLang.Architecture.ServiceResidentWitnessElf.Relay
