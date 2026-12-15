import FormLang.Architecture.ServicePlatformPeerEffect
import FormLang.Architecture.ServicePlatformPeerFetch
import FormLang.Architecture.ServicePlatformYield

namespace FormLang.Architecture.ServicePlatformPeerPaid
open Backend.X64 Backend.X64ShippedAccept BootByteWalk
open ServiceLoaderTrace (QuotaKey)
open ServicePlatformInitBytes (byte)

def post (m : Bytes) := ServicePlatformUserTextWalk.post
  (ServicePlatformUserTextWalk.post (ServicePlatformPeerEffect.finalRam m) .b) .b

private theorem frame (m : Bytes) (a : Nat)
    (away : a < 0x1010c4 ∨ (0x107000 ≤ a ∧ a < 0x10d000) ∨ 0x111000 ≤ a) :
    post m a = m a := by
  have walk (n : Bytes) : ServicePlatformUserTextWalk.post n .b a = n a := by
    apply ServicePlatformPeerFetch.off
    change a < 0x10d000 ∨ 0x111000 ≤ a
    omega
  rw [post, walk, walk]
  apply ServicePlatformPeerEffect.frame _ _ _ (by omega) (by omega)
  intro t l hl
  cases t <;> simp only [Sys.KBootPages.root] <;> omega

theorem paid {ram x scratch gf retire B lsr o e w} {p : ServiceRun.Pair staged B lsr}
    (s : ServicePlatformYield.Selected ram x scratch gf retire p o e w) :
    (∀ a, QuotaKey a → a%8 = 0 → word (post (byte w)) a = x.m.mem a) ∧
    ∀ i, Sys.KBootQuota.Held (ServicePlatformIntQuota.view (post (byte w))) i 1 false := by
  have kept (a : Nat) (key : QuotaKey a) : word (post (byte w)) a = word (byte w) a := by
    apply ServicePlatformYieldState.agree
    intro j lo hi
    apply frame
    unfold QuotaKey at key
    omega
  refine ⟨fun a key ha => (kept a key).trans (s.quota a key ha),
    fun i => (s.held i).move ⟨?_,?_⟩⟩
  · exact kept (8*Sys.KBootQuota.saved i) (by cases i <;> unfold QuotaKey <;> decide)
  · intro k hk
    apply kept
    right; right; right
    cases i <;> simp only [show Sys.KBootQuota.addr false = 0xc0040 from rfl,
      show Sys.KBootQuota.addr true = 0xc0047 from rfl] <;> omega

theorem saved (m : Bytes) (j : Nat) (hj : j < 22) :
    word (post m) (0x10cf50+8*j) = word m (0x10cf50+8*j) := by
  apply ServicePlatformYieldState.agree
  intro a lo hi
  exact frame m a (by omega)

theorem outside (m : Bytes) (a : Nat) (ext : ¬ ServicePlatform.reserved a) : post m a = m a := by
  unfold ServicePlatform.reserved at ext
  exact frame m a (by omega)

#print axioms paid
#print axioms saved
#print axioms outside
end FormLang.Architecture.ServicePlatformPeerPaid
