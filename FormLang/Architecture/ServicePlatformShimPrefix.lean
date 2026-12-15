import FormLang.Architecture.ServicePlatformShimGuards
import FormLang.Architecture.ServicePlatformShimCall
import FormLang.Architecture.ServicePlatformShimCuts

namespace FormLang.Architecture.ServicePlatformShimPrefix
open ServicePlatformShimHeader (Chain one issueChain bounds)
open ServicePlatformShimLive (Live data)
open ServicePlatformShimStep (Path)

private theorem cut {m p x q y k} (c : Chain m p x q y k) (j : Nat) (le : j ≤ k) :
    ∃ r z, Path p x m r z m j ∧ Live z m := by
  induction c generalizing j with
  | done h =>
    obtain rfl := Nat.eq_zero_of_le_zero le
    exact ⟨_,_,.done,h⟩
  | cons h eq _ ih =>
    cases j with
    | zero => exact ⟨_,_,.done,h⟩
    | succ j =>
      obtain ⟨r,z,pre,l⟩ := ih j (Nat.le_of_succ_le_succ le)
      exact ⟨r,z,.cons eq pre,l⟩

/-- Every cut through the two argument setup instructions, excluding the CALL store. -/
theorem before {x m} (h : Live x m) {q y b j}
    (p : Path 0x200006 (one x m) (data m) q y b j) (small : j < 11) :
    b = data m ∧ Live y b := by
  obtain ⟨_,loads⟩ := issueChain h
  obtain ⟨a,n,g⟩ := bounds x m
  have checks := ServicePlatformShimGuards.guardsChain loads.live a n g
  have setup := ServicePlatformShimCall.setup checks.live
  obtain ⟨_,_,pre,l⟩ := cut ((loads.append checks).append setup) j (Nat.le_of_lt_succ small)
  obtain ⟨_,rfl,rfl⟩ := ServicePlatformShimCuts.unique p pre
  exact ⟨rfl,l⟩

#print axioms before
end FormLang.Architecture.ServicePlatformShimPrefix
