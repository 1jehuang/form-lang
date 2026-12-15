import FormLang.Architecture.ServiceResidentScrubPrefix
import FormLang.Architecture.ServiceResidentScrubRegisters

/-! Ordinary uninterrupted execution. Code uses the zero-store history of the
actual path. In particular it can be unified with the data RAM when the
three text windows are still present. No continuation beyond debug OUT. -/
namespace FormLang.Architecture.ServiceResidentWipe.Scrub
open BootByteWalk (Bytes)

variable {b : ByteArray} {m : Bytes} {s : S} {r : Regs} {c : Bool} {k n : Nat}

structure Execution (b : ByteArray) (code : Source) (m : Bytes) (s : S)
    (r : Regs) (c : Bool) (n : Nat) : Prop where
  done : run code (live m) n s = some (final b r c)
  exact : ∀ j u, u.out ≠ none → (run code (live m) j s = some u ↔ j = n ∧ u = final b r c)
  past : ∀ j, n < j → run code (live m) j s = none
  cuts : ∀ j, j ≤ n → ∃ u,
    run code (live m) j s = some u ∧ run code (live m) (n-j) u = some (final b r c) ∧
    Prefix b m j u ∧ (j < n → u.out = none) ∧
    (j ≤ n-10267 → u.probes = []) ∧ (n-10267 ≤ j → u.stores = (writes b).reverse)
  cleared : ram m (final b r c).stores = wipe b m ∧ Cleared (ram m (final b r c).stores)
  output : let u := final b r c
    u.pc = 0x11e0b0 ∧ u.out = some (0xf4,codeFor c) ∧ u.zf = true ∧ u.df = false ∧
    u.ie = false ∧ ∀ q, q < 16 → u.r q =
      if q = 0 then codeFor c else if q = 4 then 0x11b020 else 0

theorem execute {code : Source} (h : check b) (ok : Intact code (writes b).reverse)
    (fresh : s.stores = [] ∧ s.probes = [])
    (pre : Path (live m) s (scanStart b r c) k) : Execution b code m s r c (k+10267) := by
  have post := confirm h r c (matches_live h m)
  have p := pre.trans post
  have valid : Intact code (final b r c).stores := by simpa only [final,result] using ok
  have out : (final b r c).out ≠ none := by rw [(final_words h r c).2.1]; simp
  have ran := p.execute valid
  refine ⟨ran,fun _ _ sent => p.replay valid out _ sent,past ran out,?_,?_,final_words h r c⟩
  · intro j le
    obtain ⟨u,l,r',left,right⟩ := p.prefix_run valid le
    obtain ⟨v,same,earlier,later⟩ := serial pre post rfl fresh.2.symm valid j le
    have eq := Option.some.inj (same.symm.trans l)
    subst v
    simp only [final,result] at later
    rw [Nat.add_sub_cancel]
    refine ⟨u,l,r',frame h m left right fresh,?_,fun hj => (earlier hj).trans fresh.2,later⟩
    intro lt
    obtain ⟨w,e,empty,_⟩ := cut ran out j lt
    exact (congrArg S.out (Option.some.inj (l.symm.trans e))).trans empty
  · simp only [final,result,ram,List.reverse_reverse]
    exact ⟨rfl,ServiceResidentWipe.cleared h m⟩

theorem direct_run {code} (h : check b) (ok : Intact code (writes b).reverse)
    (m : Bytes) (r : Regs) (zf df ie c : Bool) :
    Execution b code m (start (entry c) r zf df ie) r c 20521 :=
  execute h ok ⟨rfl,rfl⟩ (prepare h _ r zf df ie c)

theorem return_run {code} (h : check b) (ok : Intact code (writes b).reverse)
    (m : Bytes) (r : Regs) (zf df ie : Bool) :
    Execution b code m (start 0x1003da r zf df ie) r (accepted r) (cost (accepted r)) := by
  have bill (c : Bool) : cost c = ((if c then 3 else 2) + 10254) + 10267 := by cases c <;> rfl
  rw [bill]
  exact execute h ok ⟨rfl,rfl⟩ ((routed _ r zf df ie).trans (prepare h _ r _ df ie _))

theorem unified (h : check b) (text : Text m) (r : Regs) (zf df ie : Bool) :
    Execution b (ram m) m (start 0x1003da r zf df ie) r (accepted r) (cost (accepted r)) :=
  return_run h (intact text h) m r zf df ie

#print axioms execute
#print axioms direct_run
#print axioms return_run
#print axioms unified
end FormLang.Architecture.ServiceResidentWipe.Scrub
