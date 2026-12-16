import FormLang.Architecture.ServiceResidentBusCut

namespace FormLang.Architecture.ServiceResidentBus
open ServiceResidentWipe ServiceResidentWipe.Scrub
open ServiceResidentWitnessElf renaming resident → elf

/-- Exact successful cuts and OUT for the sequential resident projection. -/
theorem faithful_run {w pc c k} (p : Mapped w pc c k) (ie : Bool) (q : List Pulse) :
    (executeAt w pc ie faithful q ≠ none ↔ ticks q ≤ k) ∧
    (ticks q = k → executeAt w pc ie faithful q =
      some (final elf w.r c, wipe elf (traffic w q).1, (traffic w q).2)) ∧
    (∀ u m rs, executeAt w pc ie faithful q = some (u,m,rs) →
      (u.out ≠ none ↔ ticks q = k) ∧
      (ticks q = k → u.out = some (0xf4,codeFor c) ∧ Cleared m)) := by
  have e := p.steps ie
  have finish (h : ticks q = k) : executeAt w pc ie faithful q =
      some (final elf w.r c, wipe elf (traffic w q).1, (traffic w q).2) := by
    rw [executeAt, factor p, h, cpu, live_reader, e.done]
    simp only [Option.map_some, merge, final, result, ram, List.reverse_reverse, wipe, traffic]
  refine ⟨?_, finish, ?_⟩
  · rw [Ne, none_iff p, cpu, live_reader]
    constructor
    · exact fun ok => Nat.le_of_not_gt fun gt => ok (e.past _ gt)
    · intro le
      obtain ⟨u,ran,_⟩ := e.cuts _ le
      rw [ran]
      exact Option.some_ne_none _
  · intro u m rs ran
    have endpoint (h : ticks q = k) : u.out = some (0xf4,codeFor c) ∧ Cleared m := by
      have eq := Option.some.inj (ran.symm.trans (finish h))
      obtain ⟨hu, hm, _⟩ := (Prod.mk.inj eq).imp_right Prod.mk.inj
      rw [hu, hm]
      have checked := ServiceResidentWitnessElf.Return.wipeCode
      exact ⟨(final_words checked w.r c).2.1, ServiceResidentWipe.cleared checked (traffic w q).1⟩
    refine ⟨⟨fun out => ((e.exact _ u out).mp (cut p ran).1).1, ?_⟩, endpoint⟩
    intro h
    rw [(endpoint h).1]
    exact Option.some_ne_none _

#print axioms faithful_run
end FormLang.Architecture.ServiceResidentBus
