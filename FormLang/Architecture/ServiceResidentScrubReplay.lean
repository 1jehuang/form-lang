import FormLang.Architecture.ServiceResidentScrubAccess
import FormLang.Architecture.ServiceResidentScrubHistory
import FormLang.Architecture.ServiceResidentScrubCut

/-! Execute a path with ordinary fetch from each intermediate image. Store
and scan prefixes need not be complete before this lemma applies. -/
namespace FormLang.Architecture.ServiceResidentWipe.Scrub
open BootByteWalk (Bytes)

variable {rd : Reader} {code : Source} {s t : S} {k n : Nat}

theorem Path.execute (p : Path rd s t n) (valid : Intact code t.stores) :
    Scrub.run code rd n s = some t := by
  induction p with
  | refl => rfl
  | @step s u t op len k f a rest ih =>
    have all := valid _ (Path.histories (.step f a rest)).1
    have one : Scrub.step code rd s = some u := by
      rw [Scrub.step,f all]
      exact a
    rw [Scrub.run,one]
    exact ih valid

theorem Path.prefix_run (p : Path rd s t n) (valid : Intact code t.stores) (bound : k ≤ n) :
    ∃ u, run code rd k s = some u ∧ run code rd (n-k) u = some t ∧
      Path rd s u k ∧ Path rd u t (n-k) := by
  obtain ⟨u,l,r⟩ := p.split k bound
  exact ⟨u,l.execute (valid.smaller r.histories.1),r.execute valid,l,r⟩

theorem Path.replay (p : Path rd s t n) (valid : Intact code t.stores)
    (out : t.out ≠ none) (u : S) (sent : u.out ≠ none) :
    run code rd k s = some u ↔ k = n ∧ u = t := by
  constructor
  · intro eq
    have same := (first (p.execute valid) out k).mp ⟨u,eq,sent⟩
    subst k
    exact ⟨rfl,Option.some.inj (eq.symm.trans (p.execute valid))⟩
  · rintro ⟨rfl,rfl⟩
    exact p.execute valid

#print axioms Path.execute
#print axioms Path.prefix_run
#print axioms Path.replay
end FormLang.Architecture.ServiceResidentWipe.Scrub
