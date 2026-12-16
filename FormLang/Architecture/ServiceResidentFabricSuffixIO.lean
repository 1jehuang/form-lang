import FormLang.Architecture.ServiceResidentFabricLimit
import FormLang.Architecture.ServiceResidentFabricOutcome

namespace FormLang.Architecture.ServiceResidentWitnessElf.Enroll.Fabric
open Backend.X64
open ServicePilotWirePoll (Status)
open ServiceResidentWipe ServiceResidentBus
open BootByteWalk (Bytes)
open Nonce.Shared (backing fill blend)


variable {ram cpu plan x ie st d q u rs}

private theorem externalRun (boot : Startup.Run ram cpu plan x)
    (a : execute x ie st d q = some (u,rs)) (p : List Pulse) (zero : ticks p = 0) :
    Fabric.run x ie st d p u = some (merge (ServiceResidentDma.run resident (events p) (memory u)) u) := by
  induction p generalizing q u rs with
  | nil =>
    obtain ⟨v,c⟩ := cut boot a
    simp only [Fabric.run, events, ServiceResidentDma.run, merge, c.state,
      memory_install c.frame.path, twice, absorb]
  | cons h p ih =>
    cases h with
    | cpu => simp [ticks] at zero
    | io e =>
      obtain ⟨v,c⟩ := cut boot a
      let z := ServiceResidentDma.run resident [e] (memory u)
      have next : execute x ie st d (q ++ [.io e]) = some (install z.1 u, rs ++ z.2) := by
        unfold execute at a ⊢
        rw [Fabric.join,a]
        simp only [Fabric.run, bind, Option.bind, pure, List.append_nil, z]
      have tail := ih next zero
      have wb : memory (install z.1 u) = z.1 := c.writeback e
      rw [wb] at tail
      rw [Fabric.run, events, show e :: events p = [e] ++ events p from rfl,
        ServiceResidentDma.run_append resident [e] (events p)]
      simp only [z] at tail
      simp only [tail, bind, Option.bind, pure, merge, twice]

/-- After completion only external pulses can run, using the cut's actual RAM. -/
theorem halted (boot : Startup.Run ram cpu plan x) (a : execute x ie st d q = some (u,rs))
    (done : Done u) (p : List Pulse) :
    (Fabric.run x ie st d p u ≠ none ↔ ticks p = 0) ∧
    (ticks p = 0 → Fabric.run x ie st d p u = some (merge (ServiceResidentDma.run resident (events p) (memory u)) u)) := by
  obtain ⟨v,c⟩ := cut boot a
  have l := limit boot (timeline c.path ((effect _ _).1.mp (c.state ▸ done)))
  have io := externalRun boot a p
  refine ⟨⟨fun ok => ?_, fun zero => by rw [io zero]; simp⟩,io⟩
  have all : execute x ie st d (q ++ p) ≠ none := by
    unfold execute at a ⊢
    rw [Fabric.join,a]
    cases h : Fabric.run x ie st d p u with
    | none => exact (ok h).elim
    | some out => simp [h]
  have le := (l.accepted _).mp all
  rw [ticks_append] at le
  omega

#print axioms halted
end FormLang.Architecture.ServiceResidentWitnessElf.Enroll.Fabric
