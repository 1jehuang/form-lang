import FormLang.Architecture.ServicePlatformShimLive

namespace FormLang.Architecture.ServicePlatformShimMerge
open BootByteWalk ServicePlatformDma ServicePlatformFirstWrites
open ServicePlatform (reserved)
open ServicePlatformShimLive (data)
open ServicePlatformShimStack (tagged)
open ServicePlatformUserTextWalk (postAt)

private theorem dirty_merge (m n : Bytes) (a : Nat) (ha : reserved a) :
    dirty (merge m n) a = merge (dirty m a) n := by
  funext j
  by_cases eq : j = a
  · subst j
    rw [inside _ _ _ ha]
    simp only [dirty, mark, ite_true, inside m n a ha]
  · simp only [dirty, mark, ite_eq_right eq, merge]

theorem post (m n : Bytes) : ServicePlatformShimLive.post (merge m n) =
    merge (ServicePlatformShimLive.post m) n := by
  simp only [ServicePlatformShimLive.post, ServicePlatformShimStack.post, tagged, data,
    ServicePlatformShimData.post, postAt]
  iterate 8 rw [mark_merge _ _ _ (by unfold reserved; decide)]
  rw [dirty_merge _ _ _ (by unfold reserved; decide)]
  funext j
  by_cases hj : reserved j
  · rw [inside _ _ _ hj]
    simp only [ServicePlatformFirstWrites.put, inside _ _ _ hj]
  · have bounds : 0x100000 ≤ Backend.X64.Guest.Shim.slotPA .a ∧
        Backend.X64.Guest.Shim.slotPA .a + 8 ≤ 0x800000 := by decide
    rw [outside _ _ _ hj, off _ _ _ _ (by unfold reserved at hj; omega), outside _ _ _ hj]

theorem outside (m : Bytes) (a : Nat) (h : ¬reserved a) :
    ServicePlatformShimLive.post m a = m a := by
  have same : merge m m = m := by funext j; simp [merge]
  have eq := post m m
  rw [same] at eq
  rw [eq, ServicePlatformDma.outside _ _ _ h]

#print axioms post
#print axioms outside
end FormLang.Architecture.ServicePlatformShimMerge
