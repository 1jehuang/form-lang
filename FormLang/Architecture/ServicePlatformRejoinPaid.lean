import FormLang.Architecture.ServicePlatformRejoinFetch
import FormLang.Architecture.ServicePlatformPeerEffect
import FormLang.Architecture.ServicePlatformPeerFetch
import FormLang.Architecture.ServicePlatformYieldPaid

namespace FormLang.Architecture.ServicePlatformRejoinPaid
open Backend.X64 Backend.X64ShippedAccept BootByteWalk
open ServiceLoaderTrace (QuotaKey)

def post (m : Bytes) := ServicePlatformRejoinFetch.post (ServicePlatformPeerEffect.finalRamAt false m) .a

private theorem frame (m : Bytes) (a : Nat)
    (away : a < 0x1010c4 ∨ (0x107000 ≤ a ∧ a < 0x10d000) ∨ 0x111000 ≤ a) :
    post m a = m a := by
  have walk (n : Bytes) : ServicePlatformUserTextWalk.post n .a a = n a := by
    apply ServicePlatformPeerFetch.off
    change a < 0x103000 ∨ 0x107000 ≤ a
    omega
  rw [post, ServicePlatformRejoinFetch.post, walk, walk, walk, walk]
  apply ServicePlatformPeerEffect.frame_at false _ _ _ (by omega) (by omega)
  intro t l hl
  cases t <;> simp only [Sys.KBootPages.root] <;> omega

theorem paid {m : Bytes} {x : XSt}
    (quota : ∀ a, QuotaKey a → a%8 = 0 → word m a = x.m.mem a)
    (held : ∀ i, Sys.KBootQuota.Held (ServicePlatformIntQuota.view m) i 1 false) :
    (∀ a, QuotaKey a → a%8 = 0 → word (post m) a = x.m.mem a) ∧
    ∀ i, Sys.KBootQuota.Held (ServicePlatformIntQuota.view (post m)) i 1 false := by
  have kept (a : Nat) (key : QuotaKey a) : word (post m) a = word m a := by
    apply ServicePlatformYieldState.agree
    intro j lo hi
    apply frame
    unfold QuotaKey at key
    omega
  refine ⟨fun a key ha => (kept a key).trans (quota a key ha),
    fun i => (held i).move ⟨?_,?_⟩⟩
  · exact kept (8*Sys.KBootQuota.saved i) (by cases i <;> unfold QuotaKey <;> decide)
  · intro k hk
    apply kept
    right; right; right
    cases i <;> simp only [show Sys.KBootQuota.addr false = 0xc0040 from rfl,
      show Sys.KBootQuota.addr true = 0xc0047 from rfl] <;> omega

theorem saved (m : Bytes) (i : Bool) (j : Nat) (hj : j < 22) :
    word (post m) (BootInterrupt.frame i + 8*j) = word m (BootInterrupt.frame i + 8*j) := by
  apply ServicePlatformYieldState.agree
  intro a lo hi
  have bounds : (0x107000 ≤ BootInterrupt.frame i ∧ BootInterrupt.frame i + 176 ≤ 0x10d000) ∨
      0x111000 ≤ BootInterrupt.frame i := by cases i <;> decide
  exact frame m a (by omega)

theorem outside (m : Bytes) (a : Nat) (ext : ¬ ServicePlatform.reserved a) : post m a = m a := by
  unfold ServicePlatform.reserved at ext
  exact frame m a (by omega)

#print axioms paid
#print axioms saved
#print axioms outside
end FormLang.Architecture.ServicePlatformRejoinPaid
