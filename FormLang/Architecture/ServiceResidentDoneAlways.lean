import FormLang.Architecture.ServiceResidentDoneWhole
import FormLang.Architecture.ServiceResidentDoneParked

namespace FormLang.Architecture.ServiceResidentWitnessElf.Done
open Backend.X64 Sys.KResident
open ServicePilotWirePoll (Status)
open Enroll (S Core machine point)

/-- Under infinite silence every cut from CALL in the fixed 64-bit resident
projection is defined and nonterminal, including cuts during enrollment. -/
theorem silent {ram x h s st d f} (a : Enroll.Started ram x st d h s)
    (q : Mask.Forever st d f s) (ie : Bool) (k : Nat) :
    ∃ u, launch x ie st d f k = some u ∧ ¬Terminal u := by
  obtain ⟨v, flow, _⟩ := quiet_forever q (k + 1)
  have later := flow.whole a ie
  unfold launch at later ⊢
  cases cut : runAt x ie st d f k (.before (.prior (.prior (.setup (Prime.start x))))) with
  | none =>
    rw [← Nat.add_assoc, Nat.add_comm _ k, Nat.add_assoc, runAt_add, cut] at later
    contradiction
  | some u =>
    refine ⟨u, rfl, fun done => ?_⟩
    rw [(Done.first cut done).2.1 _ (by omega)] at later
    contradiction

#print axioms silent

end FormLang.Architecture.ServiceResidentWitnessElf.Done
