import FormLang.Architecture.ServicePlatformInvokeKeep

namespace FormLang.Architecture.ServicePlatformInvokeStatus
open Backend.X64 Backend.X64ShippedAccept BootByteWalk Sys.KBootPages

def pair (m : Bytes) := (word m 0x107000, word m 0x107008)

private theorem firstOff (n : Bytes) (a : Nat) (ne : a ≠ 0x106008)
    (sep : a < 0x107000 ∨ 0x107008 ≤ a) : ServicePlatformInvokePost.put n 0 1 a = n a := by
  rw [ServicePlatformInvokePost.put, show Placement.dataPA .a + 0 = 0x107000 from rfl,
    ServicePlatformFirstWrites.off _ _ _ _ sep, ServicePlatformInvokeExitData.off _ a ne]

/-- The first write alone is NOT a completed output observation: the value is still 1.
These are byte states, with no assumption about interrupt timing. -/
theorem status {m n : Bytes} (pages : ServicePlatformShimPages.Pages m)
    (h : ServicePlatformInvokeStep.Keeps m n) :
    pair n = (41,1) ∧ pair (ServicePlatformInvokePost.put n 0 1) = (1,1) ∧
    pair (ServicePlatformInvokePost.post n) = (1,42) := by
  have stagedWord (j : Nat) (small : j < 2) :
      word n (Placement.dataPA .a + 8*j) = entry staged (root .a + 4) j := by
    refine Eq.trans (ServicePlatformYieldState.agree ?_) (pages .a j (by omega))
    intro a _ hi
    rw [show Placement.dataPA .a = 0x107000 from rfl] at hi
    exact h.first a (by omega)
  have input : word n 0x107000 = 41 := by
    refine (stagedWord 0 (by decide)).trans ?_
    simp only [entry, stagedView.le]
    decide +kernel
  have value : word n 0x107008 = 1 := by
    refine (stagedWord 1 (by decide)).trans ?_
    simp only [entry, stagedView.le]
    decide +kernel
  have out := ServicePlatformInvokePost.words n
  refine ⟨Prod.ext input value, Prod.ext ?_ ?_, Prod.ext out.1 out.2⟩
  · exact ServicePlatformFirstWrites.readback _ 0x107000 1
  · refine Eq.trans (ServicePlatformYieldState.agree ?_) value
    intro a lo _
    exact firstOff n a (by omega) (.inr lo)

theorem off {m n : Bytes} (h : ServicePlatformInvokeStep.Keeps m n) (a : Nat)
    (ok : ServicePlatformInvokeKeep.Protected a) : ServicePlatformInvokePost.put n 0 1 a = m a := by
  unfold ServicePlatformInvokeKeep.Protected at ok
  exact (firstOff n a (by omega) (by omega)).trans (h.first a (by omega))

#print axioms status
#print axioms off
end FormLang.Architecture.ServicePlatformInvokeStatus
