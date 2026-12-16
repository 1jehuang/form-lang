import FormLang.Architecture.ServiceResidentBusCut

/-! The first blocked CPU pulse in the sequential resident projection. -/
namespace FormLang.Architecture.ServiceResidentBus
open ServiceResidentWipe ServiceResidentWipe.Scrub
open ServiceResidentWitnessElf renaming resident → elf
open ServicePilotLiveDecode (bytes)

def startAt (w : Backend.X64.XSt) (pc : Nat) (ie : Bool) := start pc w.r w.zf w.df ie

theorem frontier {w pc c k} (p : Mapped w pc c k) (ie : Bool) (f : Sense) :
    ∃ n t, Guard elf (bytes w) (reader f (bytes w)) (startAt w pc ie) (k-10267) c n t ∧
      k-10267+n ≤ k ∧ ∀ q : List Pulse,
      (executeAt w pc ie f q ≠ none ↔ ticks q ≤ k-10267+n) ∧
      (ticks q = k-10267+n → executeAt w pc ie f q = some (merge (traffic w q) t)) ∧
      (k-10267+n < ticks q → ∃ a b, q = a ++ .cpu :: b ∧ ticks a = k-10267+n ∧
        executeAt w pc ie f a = some (merge (traffic w a) t) ∧
        executeAt w pc ie f (a ++ [.cpu]) = none) := by
  obtain ⟨n,t,g,bound⟩ := p.guard ie (reader f (bytes w))
  have live (q : List Pulse) : executeAt w pc ie f q ≠ none ↔ ticks q ≤ k-10267+n := by
    constructor
    · intro ok
      obtain ⟨⟨u,m,rs⟩,ran⟩ := Option.ne_none_iff_exists'.mp ok
      exact (g.exact _).mp ⟨u,(ServiceResidentBus.cut p ran).1⟩
    · intro le
      obtain ⟨u,ran⟩ := (g.exact _).mpr le
      intro blocked
      exact Option.some_ne_none u (ran.symm.trans ((none_iff p ie f q).mp blocked))
  have last (q : List Pulse) (eq : ticks q = k-10267+n) :
      executeAt w pc ie f q = some (merge (traffic w q) t) := by
    have done : cpu w pc ie f (bytes w) (k-10267+n) = some t := g.done
    rw [executeAt, factor p, eq, done]
    rfl
  refine ⟨n,t,g,bound,fun q => ⟨live q,last q,?_⟩⟩
  intro lt
  obtain ⟨a,b,eq,cost⟩ := split q _ lt
  refine ⟨a,b,eq,cost,last a cost,?_⟩
  apply Classical.byContradiction
  intro ok
  have le := (live _).mp ok
  rw [ticks_append,cost] at le
  exact Nat.not_succ_le_self _ le

#print axioms frontier
end FormLang.Architecture.ServiceResidentBus
