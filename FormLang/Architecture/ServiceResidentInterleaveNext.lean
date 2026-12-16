import FormLang.Architecture.ServiceResidentInterleaveDefs

namespace FormLang.Architecture.ServiceResidentWitnessElf.Done.Bus
open Backend.X64
open ServicePilotWirePoll (Status)
open ServiceResidentWipe ServiceResidentBus
open BootByteWalk (Bytes)
open Nonce.Shared (backing fill blend)
open Enroll (S Core machine point)
open Enroll.Fabric (overlay)

/-- Progress at any defined fuel of the resident projection. -/
theorem next {ram x h st d f n s t} (a : Entry ram x h s) (p : drive st d f n s = some t) :
    endPC t.pc ∨ Mask.Parked t ∨ ∃ u, Flow st d f 1 t u := by
  have live {u} (run : drive st d f (n+1) s = some u) : ∃ v, Flow st d f 1 t v := by
    obtain ⟨v, front, tick⟩ := (a.path run).cut n (Nat.le_succ n)
    have eq := Option.some.inj (front.run.symm.trans p)
    subst v
    exact ⟨u, by simpa using tick⟩
  have defined : drive st d f n s ≠ none := by rw [p]; exact nofun
  rcases a.total st d f with inf | ⟨k, u, stuck⟩ | ⟨k, u, decision⟩
  · obtain ⟨_, path, _⟩ := quiet_forever inf (n+1)
    exact .inr (.inr (live path.run))
  · obtain ⟨cost, cuts⟩ := parked stuck
    rcases Nat.lt_or_eq_of_le ((cost n).mp defined) with lt | rfl
    · obtain ⟨_, path, _⟩ := cuts (n+1) lt
      exact .inr (.inr (live path.run))
    · have eq := Option.some.inj ((prior stuck.path).symm.trans p)
      subst u
      exact .inr (.inl stuck.park)
  · have c := decision.clock
    rcases Nat.lt_or_eq_of_le ((c.cost n).mp defined) with lt | rfl
    · obtain ⟨_, run, _⟩ := c.cuts (n+1) lt
      exact .inr (.inr (live run))
    · have eq := Option.some.inj (c.path.run.symm.trans p)
      subst u
      exact .inl c.done

#print axioms next

end FormLang.Architecture.ServiceResidentWitnessElf.Done.Bus
