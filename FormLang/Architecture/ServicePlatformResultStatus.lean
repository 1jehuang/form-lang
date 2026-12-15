import FormLang.Architecture.ServicePlatformResultKeep
import FormLang.Architecture.ServicePlatformInvokePost

namespace FormLang.Architecture.ServicePlatformResultStatus
open Backend.X64 Backend.X64ShippedAccept BootByteWalk Sys.KBootPages

open ServicePlatformInvokePost (putAt postAt words_at off_at)

def pair (m : Bytes) := (word m 0x111000, word m 0x111008)

private theorem firstOff (n : Bytes) (a : Nat) (ne : a ≠ 0x110010)
    (sep : a < 0x111000 ∨ 0x111008 ≤ a) : putAt .b n 0 1 a = n a := by
  rw [putAt, show Placement.dataPA .b + 0 = 0x111000 from rfl,
    ServicePlatformFirstWrites.off _ _ _ _ sep, ServicePlatformInvokeExitData.off_at .b _ a ne]

/-- The first write alone is NOT a completed output observation: the value is still 1.
These are byte states, with no assumption about interrupt timing. -/
theorem status {m n : Bytes} (req : ServicePlatformShimLive.Request .b m)
    (h : ServicePlatformInvokeStep.Keeps m n .b) :
    pair n = (0,1) ∧ pair (putAt .b n 0 1) = (1,1) ∧
    pair (postAt .b n) = (1,255) := by
  have stagedWord (j : Nat) (small : j < 2) :
      word n (Placement.dataPA .b + 8*j) = entry staged (root .b + 4) j := by
    refine Eq.trans (ServicePlatformYieldState.agree ?_) (req j (by omega))
    intro a _ hi
    rw [show Placement.dataPA .b = 0x111000 from rfl] at hi
    exact h a (.inl (show a < 0x112fc8 by omega))
  have input : word n 0x111000 = 0 := by
    refine (stagedWord 0 (by decide)).trans ?_
    simp only [entry, stagedView.le]
    decide +kernel
  have value : word n 0x111008 = 1 := by
    refine (stagedWord 1 (by decide)).trans ?_
    simp only [entry, stagedView.le]
    decide +kernel
  have out := words_at .b n
  refine ⟨Prod.ext input value, Prod.ext ?_ ?_, Prod.ext out.1 out.2⟩
  · exact ServicePlatformFirstWrites.readback _ 0x111000 1
  · refine Eq.trans (ServicePlatformYieldState.agree ?_) value
    intro a lo _
    exact firstOff n a (by omega) (.inr lo)

theorem off {m n : Bytes} (h : ServicePlatformInvokeStep.Keeps m n .b) (a : Nat)
    (ok : ServicePlatformResultKeep.Protected a) :
    n a = m a ∧ putAt .b n 0 1 a = m a ∧ postAt .b n a = m a := by
  unfold ServicePlatformResultKeep.Protected at ok
  have same := h a (show a < 0x112fc8 ∨ 0x112ff8 ≤ a by omega)
  have ne : a ≠ 0x110010 := by omega
  exact ⟨same, (firstOff n a ne (by omega)).trans same,
    (off_at .b n a ne (show a < 0x111000 ∨ 0x111010 ≤ a by omega)).trans same⟩

#print axioms status
#print axioms off
end FormLang.Architecture.ServicePlatformResultStatus
