import FormLang.Architecture.ServiceResidentScrubOutput

/-! Executable cuts for arbitrary observations, including an absent first bad
word. An unavailable SCAS has no output or register-scrub postcondition. -/
namespace FormLang.Architecture.ServiceResidentWipe.Scrub
open BootByteWalk (Bytes)

variable {b : ByteArray} {m : Bytes} {rd : Reader} {s t : S} {n k : Nat} {c : Bool}

/-- k counts the route and all stores. The suffix length n includes only
successful instructions, not the attempt to read a missing word. -/
structure Guard (b : ByteArray) (m : Bytes) (rd : Reader) (s : S) (k : Nat)
    (c : Bool) (n : Nat) (t : S) : Prop where
  bill : Bill b rd n t
  done : run (ram m) rd (k+n) s = some t
  exact : ∀ j, (∃ u, run (ram m) rd j s = some u) ↔ j ≤ k+n
  terminal : ∀ ans, observe b c (rd (writes b).reverse) = ans → Last (ram m) rd t ans
  stores : t.stores = (writes b).reverse
  cleared : ram m t.stores = wipe b m ∧ Cleared (ram m t.stores)
  cuts : ∀ j u, run (ram m) rd j s = some u →
    Prefix b m j u ∧ run (ram m) rd (k+n-j) u = some t ∧
    (j < k+n → u.out = none) ∧ (j ≤ k → u.probes = []) ∧
    (k ≤ j → u.stores = (writes b).reverse)

theorem guard_run {r : Regs} (h : check b) (txt : Text m)
    (fresh : s.stores = [] ∧ s.probes = []) (front : Path rd s (scanStart b r c) k) :
    ∃ n t, Guard b m rd s k c n t := by
  obtain ⟨n,t,p⟩ := report h (intact txt h) rd r c
  have path := front.trans p.path
  have valid : Intact (ram m) t.stores := by rw [p.done]; exact intact txt h
  have ran := path.execute valid
  have stop : step (ram m) rd t = none := by
    obtain ⟨ans,eq⟩ : ∃ ans, observe b c (rd (writes b).reverse) = ans := ⟨_,rfl⟩
    exact (p.last ans eq).stopped
  obtain ⟨length,sent⟩ := last_cut ran stop
  refine ⟨n,t,p.bill,ran,length,p.last,p.done,?_,?_⟩
  · rw [p.done,ram,List.reverse_reverse]
    exact ⟨rfl,ServiceResidentWipe.cleared h m⟩
  intro j u hu
  have bound := (length j).mp ⟨u,hu⟩
  obtain ⟨v,hv,after,left,right⟩ := path.prefix_run valid bound
  obtain rfl := Option.some.inj (hu.symm.trans hv)
  refine ⟨frame_of h m left right fresh p.done p.part, after, ?_, ?_⟩
  · intro lt
    apply Classical.byContradiction
    intro written
    exact Nat.ne_of_lt lt (sent _ _ hu written).1
  · have preserved : (scanStart b r c).stores = t.stores := by
      rw [p.done]; simp only [scanStart,core]
    obtain ⟨v,hv,earlier,later⟩ := serial front p.path preserved fresh.2.symm valid j bound
    obtain rfl := Option.some.inj (hu.symm.trans hv)
    exact ⟨fun le => (earlier le).trans fresh.2,fun le => (later le).trans p.done⟩

theorem Guard.written (g : Guard b m rd s k c n t) {u j v}
    (ran : run (ram m) rd j s = some u) (out : u.out = some (0xf4,v)) :
    j = k+n ∧ t = u ∧ Last (ram m) rd t (some v) := by
  have hi := (g.exact j).mp ⟨u,ran⟩
  have lo := (g.cuts j u ran).2.2.1
  rw [out] at lo
  have ne : ¬ j < k+n := fun lt => Option.some_ne_none _ (lo lt)
  have eq : j = k+n := by omega
  subst j
  obtain rfl := Option.some.inj (ran.symm.trans g.done)
  refine ⟨rfl,rfl,g.terminal _ ?_⟩
  generalize e : observe b c (rd (writes b).reverse) = ans
  exact ((g.terminal ans e).outputs g.done v).mp ⟨_,_,g.done,out⟩

#print axioms guard_run
#print axioms Guard.written
end FormLang.Architecture.ServiceResidentWipe.Scrub
