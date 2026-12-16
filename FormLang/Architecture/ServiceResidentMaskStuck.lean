import FormLang.Architecture.ServiceResidentMaskPlan

namespace FormLang.Architecture.ServiceResidentWitnessElf.Mask
open Backend.X64 Sys.KResident
open ServicePilotWirePoll (Status)
open Enroll (S Core machine point)

variable {st d : Status} {s : S} {x : XSt} {f : Supply}

/-- The first missing wake bounds executable fuel exactly in the resident projection. -/
theorem Start.stuck {n : Nat} (a : Start x s) (q : Traffic.Quiet st false s.reads (n+1))
    (en : Enough f s.reads n) (no : ¬ Offered f (s.reads+n)) (d : Status) :
    ∃ t, Stuck st d f s (lowCost n+(idleSteps n+1)) t ∧ t.reads = s.reads+n+1 := by
  obtain ⟨t,p,park,reads,rx,_⟩ := a.park q en d
  have absent : ¬ Offered f (t.reads-1) := by rw [reads, Nat.add_sub_cancel]; exact no
  refine ⟨t, ⟨p, park, ?_, rx, absent, ?_, ?_⟩, reads⟩
  · rw [show t.reads-s.reads = n+1 by omega]
    exact q
  · intro k
    constructor
    · intro runs
      apply Nat.le_of_not_gt
      intro lt
      obtain ⟨j, eq⟩ := Nat.exists_eq_add_of_le lt
      apply runs
      rw [eq, Nat.succ_add, ← Nat.add_succ, follow_add, p.run, Option.bind_some]
      exact no_resume park absent j
    · intro le
      obtain ⟨_,left,_⟩ := p.cut k le
      rw [left.run]
      exact nofun
  · intro k le
    obtain ⟨v,left,right⟩ := p.cut k le
    refine ⟨v, left, Nat.le_antisymm (rx ▸ right.effect.2.1) left.effect.2.1, ?_⟩
    intro done
    have rev := ((left.clock done).cost (lowCost n+(idleSteps n+1))).mp (by rw [p.run]; exact nofun)
    have same := left.run
    rw [Nat.le_antisymm le rev, p.run] at same
    have pc := park.pc
    rw [Option.some.inj same] at pc
    unfold exit at done
    omega

#print axioms Start.stuck

end FormLang.Architecture.ServiceResidentWitnessElf.Mask
