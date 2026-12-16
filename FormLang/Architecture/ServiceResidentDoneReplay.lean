import FormLang.Architecture.ServiceResidentDoneTimeline
import FormLang.Architecture.ServiceResidentDoneExact

namespace FormLang.Architecture.ServiceResidentWitnessElf.Done
open Backend.X64 Sys.KResident
open ServicePilotWirePoll (Status)
open Enroll (S Core machine point)

/-- Terminal launch and replayable prefixes in the fixed 64-bit resident projection. -/
structure Finished (x : XSt) (ie : Bool) (st d : Status) (f : Mask.Supply) (n : Nat)
    (t : State) : Prop where
  actual : launch x ie st d f n = some t
  done : Terminal t
  unique : ∀ k, (∃ u, launch x ie st d f k = some u ∧ Terminal u) ↔ k = n
  past : ∀ k, n < k → launch x ie st d f k = none
  cuts : ∀ k ≤ n, ∃ u, launch x ie st d f k = some u ∧
    runAt x ie st d f (n - k) u = some t ∧ (k < n → ¬Terminal u) ∧
    reads u ≤ reads t ∧ cursor u ≤ cursor t ∧ ∀ (alt data : Status) (g : Mask.Supply),
      (∀ q, q < reads u → alt q = st q) → (∀ q, q < cursor u → data q = d q) →
      (∀ q, q ≤ reads u → g q = f q) → launch x ie alt data g k = some u

theorem finished {x ie st d f n t} (p : launch x ie st d f n = some t) (term : Terminal t) :
    Finished x ie st d f n t := by
  unfold launch at p
  obtain ⟨unique, past, cuts⟩ := first p term
  refine ⟨p, term, unique, past, ?_⟩
  intro k le
  obtain ⟨u, pre, post, prior⟩ := cuts k le
  obtain ⟨r, c, _⟩ := stable post
  exact ⟨u, pre, post, prior, r, c, (stable pre).2.2⟩

#print axioms finished
end FormLang.Architecture.ServiceResidentWitnessElf.Done
