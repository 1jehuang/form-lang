import FormLang.Architecture.ServicePlatformPeerEffect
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

theorem resume (m n : Bytes) : finalRam (merge m n) = merge (finalRam m) n := by
  rw [finalRam, published, armed, post_merge, store _ _ _ _ (by decide) (by decide),
    post_merge, store _ _ _ _ (by decide) (by decide), post_merge]
  rfl

theorem fetch (m n : Bytes) :
    ServicePlatformUserTextWalk.post (ServicePlatformUserTextWalk.post (merge m n) .b) .b =
      merge (ServicePlatformUserTextWalk.post (ServicePlatformUserTextWalk.post m .b) .b) n := by
  have step (u : Bytes) : ServicePlatformUserTextWalk.post (merge u n) .b = merge (ServicePlatformUserTextWalk.post u .b) n := by
    simp only [ServicePlatformUserTextWalk.post]
    iterate 4 rw [mark_merge _ _ _ (by unfold reserved; decide)]
  rw [step, step]

end FormLang.Architecture.ServicePlatformPeerMerge
