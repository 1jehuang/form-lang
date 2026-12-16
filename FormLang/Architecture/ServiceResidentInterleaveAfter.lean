import FormLang.Architecture.ServiceResidentInterleaveFactor
import FormLang.Architecture.ServiceResidentDoneReplay

namespace FormLang.Architecture.ServiceResidentWitnessElf.Done.Bus
open Backend.X64
open ServicePilotWirePoll (Status)
open ServiceResidentWipe ServiceResidentBus
open BootByteWalk (Bytes)
open Nonce.Shared (backing fill blend)
open Enroll (S Core machine point)
open Enroll.Fabric (overlay)

variable {ram cpu plan x ie st d f q u rs}

theorem externalRun (boot : Startup.Run ram cpu plan x)
    (a : execute x ie st d f q = some (u,rs)) (p : List Pulse) (zero : ticks p = 0) :
    Bus.run x ie st d f p u = some (merge (ServiceResidentDma.run resident (events p) (memory u)) u) := by
  induction p generalizing q u rs with
  | nil =>
    obtain ⟨v,c⟩ := cut boot a
    simp only [Bus.run, events, ServiceResidentDma.run, merge, c.state,
      memory_install boot c.frame.path, twice, absorb]
  | cons h p ih =>
    cases h with
    | cpu => simp [ticks] at zero
    | io e =>
      obtain ⟨v,c⟩ := cut boot a
      let z := ServiceResidentDma.run resident [e] (memory u)
      have next : execute x ie st d f (q ++ [.io e]) = some (install z.1 u, rs ++ z.2) := by
        unfold execute at a ⊢
        rw [Bus.join,a]
        simp only [Bus.run, bind, Option.bind, pure, List.append_nil, z]
      have tail := ih next zero
      have wb : memory (install z.1 u) = z.1 := c.writeback boot e
      rw [wb] at tail
      rw [Bus.run, events, show e :: events p = [e] ++ events p from rfl,
        ServiceResidentDma.run_append resident [e] (events p)]
      simp only [z] at tail
      simp only [tail, bind, Option.bind, pure, merge, twice]

/-- After completion only external pulses can run, using the cut's actual RAM. -/
theorem halted (boot : Startup.Run ram cpu plan x) (a : execute x ie st d f q = some (u,rs))
    (done : Terminal u) (p : List Pulse) :
    (Bus.run x ie st d f p u ≠ none ↔ ticks p = 0) ∧
    (ticks p = 0 → Bus.run x ie st d f p u = some (merge (ServiceResidentDma.run resident (events p) (memory u)) u)) := by
  obtain ⟨v,c⟩ := cut boot a
  have last := finished c.path ((terminal _ _).mp (c.state ▸ done))
  have io := externalRun boot a p
  refine ⟨⟨fun ok => ?_, fun zero => by rw [io zero]; simp⟩,io⟩
  have all : execute x ie st d f (q ++ p) ≠ none := by
    unfold execute at a ⊢
    rw [Bus.join,a]
    cases h : Bus.run x ie st d f p u with
    | none => exact (ok h).elim
    | some out => simp [h]
  apply Nat.eq_zero_of_not_pos
  intro pos
  apply all
  rw [Bus.factor boot, ticks_append, last.past _ (Nat.lt_add_of_pos_right pos)]
  rfl

#print axioms externalRun
#print axioms halted
end FormLang.Architecture.ServiceResidentWitnessElf.Done.Bus
