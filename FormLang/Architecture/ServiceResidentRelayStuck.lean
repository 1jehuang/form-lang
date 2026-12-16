import FormLang.Architecture.ServiceResidentRelayFactor
import FormLang.Architecture.ServiceResidentRelayFirst

namespace FormLang.Architecture.ServiceResidentWitnessElf.Relay
open Backend.X64
open ServicePilotWirePoll (Status)
open ServiceResidentWipe ServiceResidentBus
open Enroll (S machine)
open Done (State)
open Done.Bus (install memory merge)
open Enroll.Fabric (overlay)

/-- With no wake at the parked CALL, device traffic can continue but CPU
fuel cannot advance past the park or reach a terminal OUT. -/
theorem stuck {ram c plan x ie st d f h s n t} (boot : Startup.Run ram c plan x)
    (a : Enroll.Started ram x st d h s) (p : Mask.Stuck st d f s n t) :
    let k := Enroll.price s.reads h + n
    ∀ q, (execute x ie st d f q ≠ none ↔ ticks q ≤ k) ∧
      (ticks q = k → execute x ie st d f q = some (merge (Nonce.Shared.traffic x q) (.active t))) ∧
      ∀ u rs, execute x ie st d f q = some (u,rs) → ¬ Terminal u := by
  intro k q
  obtain ⟨path, _, past⟩ := Done.stalled a p ie
  have reachedPark := initial boot path
  have halt : step x ie st d f (.active t) = none := by
    have more := past (k+1) (Nat.lt_succ_self k)
    unfold Done.launch at more path
    rw [Done.runAt_add, path, Option.bind_some, Done.runAt] at more
    rw [step, ite_eq_right (show ¬ packet t.pc by rw [p.park.pc]; decide)]
    cases e : Done.stepAt x ie st d f (.active t) with
    | none => rfl
    | some v => rw [e] at more; contradiction
  unfold launch at reachedPark
  by_cases le : ticks q ≤ k
  · have prefixRun := reachedPark
    change cpu x ie st d f k _ = _ at prefixRun
    rw [← Nat.add_sub_of_le le, cpu_add] at prefixRun
    obtain ⟨v,run,_⟩ := Option.bind_eq_some_iff.mp prefixRun
    refine ⟨iff_of_true ?_ le, ?_, ?_⟩
    · rw [factor boot, launch, run]; simp
    · intro eq
      rw [factor boot, eq, launch, reachedPark]; rfl
    · intro u rs r out
      obtain ⟨w, z⟩ := cut boot r
      have cpuRun := z.path
      unfold launch at cpuRun
      rcases Nat.eq_or_lt_of_le le with eq | lt
      · rw [eq, reachedPark] at cpuRun
        cases Option.some.inj cpuRun
        exact (show ¬ Terminal (.active t) by rw [Terminal, p.park.pc]; decide) (z.done.mp out)
      · rw [(first cpuRun (z.done.mp out)).2.1 k lt] at reachedPark
        contradiction
  · have gt := Nat.lt_of_not_ge le
    obtain ⟨j, eq⟩ := Nat.exists_eq_add_of_lt gt
    have blocked : execute x ie st d f q = none := by
      rw [factor boot, eq, Nat.add_assoc, launch, cpu_add, reachedPark, Option.bind_some, cpu, halt]
      rfl
    simp [blocked, le, Nat.ne_of_gt gt]

#print axioms stuck
end FormLang.Architecture.ServiceResidentWitnessElf.Relay
