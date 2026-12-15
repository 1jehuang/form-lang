import FormLang.Architecture.ServicePlatformShimGuards
import FormLang.Architecture.ServicePlatformShimCall
import FormLang.Architecture.ServicePlatformShimCuts

namespace FormLang.Architecture.ServicePlatformShimPrefix
open ServicePlatformShimHeader (ChainAt one oneAt issueChain_at bounds_at)
open Sys.KBootPages (Tenant)
open ServicePlatformShimLive (Live data dataAt)
open ServicePlatformShimStep (Path)

private theorem cut {t m p x q y k} (c : ChainAt t m p x q y k) (j : Nat) (le : j ≤ k) :
    ∃ r z, Path p x m r z m j ∧ Live z m t := by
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
theorem before_at (t : Tenant) {x m} (h : Live x m t) {q y b j}
    (p : Path 0x200006 (oneAt t x m) (dataAt t m) q y b j) (small : j < 11) :
    b = dataAt t m ∧ Live y b t := by
  obtain ⟨_,loads⟩ := issueChain_at t h
  obtain ⟨a,n,g⟩ := bounds_at t x m
  have checks := ServicePlatformShimGuards.guardsChain_at t loads.live a n g
  have setup := ServicePlatformShimCall.setup_at t checks.live
  obtain ⟨_,_,pre,l⟩ := cut ((loads.append checks).append setup) j (Nat.le_of_lt_succ small)
  obtain ⟨_,rfl,rfl⟩ := ServicePlatformShimCuts.unique p pre
  exact ⟨rfl,l⟩

/-- Every cut through the two argument setup instructions, excluding the CALL store. -/
theorem before {x m} (h : Live x m) {q y b j}
    (p : Path 0x200006 (one x m) (data m) q y b j) (small : j < 11) :
    b = data m ∧ Live y b :=
  before_at .a h p small

#print axioms before_at
#print axioms before
end FormLang.Architecture.ServicePlatformShimPrefix
