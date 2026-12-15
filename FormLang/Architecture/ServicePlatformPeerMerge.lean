import FormLang.Architecture.ServicePlatformPeerEffect
import FormLang.Architecture.ServicePlatformRejoinFetch
import FormLang.Architecture.ServicePlatformDma

namespace FormLang.Architecture.ServicePlatformPeerMerge
open BootByteWalk (Bytes)
open ServicePlatform (reserved)
open ServicePlatformDma ServicePlatformPeerEffect ServicePlatformFirstWrites

private theorem store (m n : Bytes) (a v : Nat) (lo : 0x100000 ≤ a) (hi : a + 8 ≤ 0x800000) :
    put (merge m n) a v = merge (put m a v) n := by
  funext j
  by_cases hj : reserved j
  · rw [inside _ _ _ hj]
    simp only [put, inside _ _ _ hj]
  · rw [outside _ _ _ hj, off _ _ _ _ (by unfold reserved at hj; omega), outside _ _ _ hj]

theorem resume_at (i : Bool) (m n : Bytes) :
    finalRamAt i (merge m n) = merge (finalRamAt i m) n := by
  simp only [finalRamAt, armedAt, publishedAt, post_merge]
  rw [store _ _ _ _ (by decide) (by decide), post_merge,
    store _ _ _ _ (by decide) (by decide), post_merge]

theorem resume (m n : Bytes) : finalRam (merge m n) = merge (finalRam m) n :=
  resume_at true m n

private theorem walk (t : Sys.KBootPages.Tenant) (m n : Bytes) :
    ServicePlatformUserTextWalk.post (merge m n) t = merge (ServicePlatformUserTextWalk.post m t) n := by
  cases t <;> simp only [ServicePlatformUserTextWalk.post]
  all_goals iterate 4 rw [mark_merge _ _ _ (by unfold reserved; decide)]

theorem fetch (m n : Bytes) :
    ServicePlatformUserTextWalk.post (ServicePlatformUserTextWalk.post (merge m n) .b) .b =
      merge (ServicePlatformUserTextWalk.post (ServicePlatformUserTextWalk.post m .b) .b) n := by
  rw [walk, walk]

theorem rejoin (t : Sys.KBootPages.Tenant) (m n : Bytes) :
    ServicePlatformRejoinFetch.post (merge m n) t = merge (ServicePlatformRejoinFetch.post m t) n := by
  simp only [ServicePlatformRejoinFetch.post, walk]

end FormLang.Architecture.ServicePlatformPeerMerge
