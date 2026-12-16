import FormLang.Architecture.ServiceResidentMaskPlan

namespace FormLang.Architecture.ServiceResidentWitnessElf.Mask
open Backend.X64 Sys.KResident
open ServicePilotWirePoll (Status)
open Enroll (S Core machine point)

variable {st d : Status} {s : S} {x : XSt} {f : Supply}

/-- In the fixed resident projection, supplied misses allow arbitrarily many
idle polls. Any finite fuel cuts a strictly longer wait, ruling out exit. -/
theorem Start.forever (a : Start x s) (q : ∀ n, Traffic.Quiet st false s.reads n)
    (en : ∀ n, Enough f s.reads n) (d : Status) : Forever st d f s := by
  refine ⟨q, en, ?_, ?_⟩
  · intro k
    obtain ⟨t, p, w, _, _⟩ := a.wait (q (k+1)) (en (k+1)) d
    have lt : k < lowCost (k+1) := by simp [lowCost]; omega
    obtain ⟨v, pre, post⟩ := p.cut k (Nat.le_of_lt lt)
    refine ⟨v, pre, Nat.le_antisymm (Nat.le_trans post.effect.2.1 (Nat.le_of_eq w.rx)) pre.effect.2.1, ?_⟩
    intro done
    apply Nat.not_le_of_gt lt
    apply ((pre.clock done).cost _).mp
    rw [p.run]
    exact nofun
  · intro n
    obtain ⟨t, p, w, pc, reads⟩ := a.wait (q n) (en n) d
    exact ⟨t, p, reads, w.rx, pc⟩

#print axioms Start.forever

end FormLang.Architecture.ServiceResidentWitnessElf.Mask
