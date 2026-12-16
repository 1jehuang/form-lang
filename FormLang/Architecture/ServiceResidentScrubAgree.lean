import FormLang.Architecture.ServiceResidentScrubRefuse
import FormLang.Architecture.ServiceResidentScrubBlocked
import FormLang.Architecture.ServiceResidentScrubExact

namespace FormLang.Architecture.ServiceResidentWipe.Scrub
open BootByteWalk (Bytes)

theorem Last.stopped {code rd t ans} (a : Last code rd t ans) : step code rd t = none := by
  cases ans with
  | none => exact a.2
  | some v =>
    apply after_out
    rw [a.2.1]
    exact Option.some_ne_none _

theorem Last.out {code rd t ans} (a : Last code rd t ans) :
    t.out = ans.map (fun v => (0xf4,v)) := by
  cases ans with
  | none => exact a.1
  | some v => exact a.2.1

/-- Observable state in the resident fixed instruction projection, excluding histories. -/
def Visible (m n : Bytes) (s t : S) : Prop :=
  s.pc = t.pc ∧ s.out = t.out ∧ s.zf = t.zf ∧ s.df = t.df ∧ s.ie = t.ie ∧
  (∀ q, q < 16 → s.r q = t.r q) ∧ ram m s.stores = ram n t.stores

theorem Last.agree {b m n code code' rd rd' s t v} (h : check b)
    (l : Last code rd s (some v)) (r : Last code' rd' t (some v))
    (ls : s.stores = (writes b).reverse) (rs : t.stores = (writes b).reverse)
    (same : ∀ a, ¬ Written a → m a = n a) : Visible m n s t := by
  obtain ⟨lp,lo,lz,ld,li,lr⟩ := l
  obtain ⟨rp,ro,rz,rdFlag,ri,rr⟩ := r
  refine ⟨lp.trans rp.symm, lo.trans ro.symm, lz.trans rz.symm, ld.trans rdFlag.symm,
    li.trans ri.symm, fun q hq => (lr q hq).trans (rr q hq).symm, ?_⟩
  simp only [ls,rs,ram,List.reverse_reverse]
  funext a
  change wipe b m a = wipe b n a
  rw [ServiceResidentWipe.exact h, ServiceResidentWipe.exact h]
  split
  · rfl
  · exact same a ‹¬ Written a›

#print axioms Last.stopped
#print axioms Last.out
#print axioms Last.agree
end FormLang.Architecture.ServiceResidentWipe.Scrub
