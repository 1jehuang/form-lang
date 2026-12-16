import FormLang.Architecture.ServiceResidentInterleaveFactor

namespace FormLang.Architecture.ServiceResidentWitnessElf.Done.Bus
open Backend.X64
open ServicePilotWirePoll (Status)
open ServiceResidentWipe ServiceResidentBus
open BootByteWalk (Bytes)
open Nonce.Shared (backing fill blend)
open Enroll (S Core machine point)
open Enroll.Fabric (overlay)

/-- In the fixed 64-bit resident projection an absent timer bounds CPU ticks,
not the number of interleaved exterior actions. -/
theorem stuck {ram cpu plan x ie st d f h s n t}
    (boot : Startup.Run ram cpu plan x)
    (a : Enroll.Started ram x st d h s) (p : Mask.Stuck st d f s n t) (q : List Pulse) :
    (execute x ie st d f q ≠ none ↔ ticks q ≤ Enroll.price s.reads h + n) ∧
    (ticks q = Enroll.price s.reads h + n → execute x ie st d f q =
      some (merge (Nonce.Shared.traffic x q) (.active t))) ∧
    ∀ u rs, execute x ie st d f q = some (u,rs) → ¬ Terminal u := by
  obtain ⟨last, _, past⟩ := stalled a p ie
  rw [Bus.factor boot]
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · intro defined
    exact Nat.le_of_not_gt fun gt => defined (by rw [past _ gt]; rfl)
  · intro le absent
    have missing := Option.map_eq_none_iff.mp absent
    unfold launch at missing last
    rw [← Nat.add_sub_of_le le, runAt_add, missing] at last
    contradiction
  · intro eq
    rw [eq, last]
    rfl
  · intro u rs run
    obtain ⟨v, path, eq⟩ := Option.map_eq_some_iff.mp run
    cases eq
    exact mt (terminal _ v).mp (unavailable a p ie _ v path)

/-- With supplied but forever quiet probes every finite mixed prefix runs
without reaching a terminal state. -/
theorem forever {ram cpu plan x ie st d f h s} (boot : Startup.Run ram cpu plan x)
    (a : Enroll.Started ram x st d h s) (p : Mask.Forever st d f s) (q : List Pulse) :
    ∃ u rs, execute x ie st d f q = some (u,rs) ∧ ¬ Terminal u := by
  obtain ⟨v, path, live⟩ := silent a p ie (ticks q)
  rw [Bus.factor boot, path]
  exact ⟨_, _, rfl, mt (terminal _ v).mp live⟩

#print axioms stuck
#print axioms forever

end FormLang.Architecture.ServiceResidentWitnessElf.Done.Bus
