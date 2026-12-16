import FormLang.Architecture.ServiceResidentSubmitFactor
import FormLang.Architecture.ServiceResidentSubmitJoin

namespace FormLang.Architecture.ServiceResidentWitnessElf.Submit
open Backend.X64
open ServicePilotWirePoll (Status)
open Sys.KResident hiding store
open Enroll (S Core machine point)
open ServiceResidentPacked (store write base place)

open ServiceResidentWipe ServiceResidentBus Enroll.Fabric

/-- Exact packet boundary and replay from the actual mixed cut in the
fixed 64-bit resident projection. -/
structure Limit (st d : Status) (n : Nat) (s v : S) (m : BootByteWalk.Bytes) : Prop where
  accepted : ∀ q, mixed st d q (overlay m s) ≠ none ↔ ticks q ≤ n
  first : ∀ q, (∃ u rs, mixed st d q (overlay m s) = some (u,rs) ∧ stopped u.pc) ↔ ticks q = n
  finish : ∀ q, ticks q = n → mixed st d q (overlay m s) =
    some (merge (ServiceResidentDma.run resident (events q) m) v)
  continueAt : ∀ {q u rs}, mixed st d q (overlay m s) = some (u,rs) →
    ∀ r, ticks q + ticks r = n →
      let z := ServiceResidentDma.run resident (events (q++r)) m
      ∃ more, mixed st d r u = some (overlay z.1 v,more) ∧ rs ++ more = z.2

theorem limit {st d n s v m} (w : Window st d n s v)
    (ready : ServiceResidentPages.Ready resident m) : Limit st d n s v m := by
  have split := factor w.path w.endAt ready
  have last (q : List Pulse) (eq : ticks q = n) : mixed st d q (overlay m s) =
      some (merge (ServiceResidentDma.run resident (events q) m) v) := by
    rw [split, eq, w.path.run]
    rfl
  refine ⟨?_, ?_, last, ?_⟩
  · intro q
    rw [split]
    by_cases le : ticks q ≤ n
    · obtain ⟨u,h,_⟩ := w.cuts _ le
      rw [h]
      exact iff_of_true (by simp) le
    · rw [w.past _ (Nat.lt_of_not_le le)]
      exact iff_of_false (by simp) le
  · intro q
    constructor
    · rintro ⟨u,rs,h,done⟩
      rw [split] at h
      obtain ⟨a,path,out⟩ := Option.map_eq_some_iff.mp h
      cases out
      exact (w.first _).mp ⟨a,path,done⟩
    · intro eq
      exact ⟨_,_,last q eq,w.endAt⟩
  · intro q u rs path r time z
    obtain ⟨a,b,more,left,right,replies⟩ := mixed_split (last (q++r) ((ticks_append _ _).trans time))
    rw [path] at left
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj left)
    exact ⟨more,right,replies.symm⟩

#print axioms Limit
#print axioms limit

end FormLang.Architecture.ServiceResidentWitnessElf.Submit
