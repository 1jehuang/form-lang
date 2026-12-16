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
/-- A terminal CPU tick is unique. If a prefix ends before it, the suffix
uses that actual marked state and appends exactly the remaining replies. -/
structure Limit (x : XSt) (ie : Bool) (st d : Status) (f : Mask.Supply) (n : Nat)
    (t : State) : Prop where
  actual : launch x ie st d f n = some t
  done : Terminal t
  accepted : ∀ q, execute x ie st d f q ≠ none ↔ ticks q ≤ n
  first : ∀ q, (∃ u rs, execute x ie st d f q = some (u,rs) ∧ Terminal u) ↔ ticks q = n
  finish : ∀ q, ticks q = n → execute x ie st d f q = some (Done.Bus.merge (Nonce.Shared.traffic x q) t)
  resume : ∀ {q u rs}, execute x ie st d f q = some (u,rs) → ∀ r, ticks q + ticks r = n →
    ∃ more, run x ie st d f r u = some (install (Nonce.Shared.traffic x (q++r)).1 t,more) ∧
      rs ++ more = (Nonce.Shared.traffic x (q++r)).2

theorem limit {ram c plan x ie st d f n t} (boot : Startup.Run ram c plan x)
    (path : launch x ie st d f n = some t) (done : Terminal t) : Limit x ie st d f n t := by
  have last (q : List Pulse) (eq : ticks q = n) : execute x ie st d f q =
      some (Done.Bus.merge (Nonce.Shared.traffic x q) t) := by
    rw [factor boot,eq,path]; rfl
  obtain ⟨unique,past,cuts⟩ := first path done
  refine ⟨path,done,?_,?_,last,?_⟩
  · intro q
    rw [factor boot]
    by_cases le : ticks q ≤ n
    · obtain ⟨u,r,_⟩ := cuts _ le
      unfold launch
      rw [r]
      exact iff_of_true (by simp) le
    · unfold launch
      rw [past _ (by omega)]
      exact iff_of_false (by simp) le
  · intro q
    constructor
    · rintro ⟨u,rs,r,h⟩
      obtain ⟨v,a⟩ := cut boot r
      exact (unique _).mp ⟨v,a.path,a.done.mp h⟩
    · intro eq
      exact ⟨_,_,last q eq,(terminal _ _).mpr done⟩
  · intro q u rs r p time
    exact continued r (last _ ((ticks_append q p).trans time))

#print axioms Limit
#print axioms limit

end FormLang.Architecture.ServiceResidentWitnessElf.Relay
