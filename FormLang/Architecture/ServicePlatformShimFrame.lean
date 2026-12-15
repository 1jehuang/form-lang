import FormLang.Architecture.ServicePlatformShimLive

namespace FormLang.Architecture.ServicePlatformShimFrame
open Backend.X64 Backend.X64ShippedAccept BootByteWalk
open ServiceLoaderTrace (QuotaKey)
open ServicePlatformShimLive (data)
open ServicePlatformShimPages (Pages)

theorem off (m : Bytes) (a : Nat) (tab : a < 0x103000 ∨ 0x107000 ≤ a)
    (slot : a < 0x108ff8 ∨ 0x109000 ≤ a) : ServicePlatformShimLive.post m a = m a :=
  (ServicePlatformShimStack.off (data m) .a 0x200039 a tab slot).trans
    (ServicePlatformShimData.off m .a a tab)

theorem pages {m} (p : Pages m) : Pages (ServicePlatformShimLive.post m) := by
  apply p.keep
  intro u a lo hi
  cases u <;> simp only [Placement.dataPA, Sys.KBootPages.root] at lo hi <;>
    exact off m a (by omega) (by omega)

theorem paid {m : Bytes} {x : XSt}
    (quota : ∀ a, QuotaKey a → a%8 = 0 → word m a = x.m.mem a)
    (held : ∀ i, Sys.KBootQuota.Held (ServicePlatformIntQuota.view m) i 1 false) :
    (∀ a, QuotaKey a → a%8 = 0 → word (ServicePlatformShimLive.post m) a = x.m.mem a) ∧
    ∀ i, Sys.KBootQuota.Held (ServicePlatformIntQuota.view (ServicePlatformShimLive.post m)) i 1 false := by
  have kept (a : Nat) (key : QuotaKey a) : word (ServicePlatformShimLive.post m) a = word m a := by
    apply ServicePlatformYieldState.agree
    intro j lo hi
    unfold QuotaKey at key
    exact off m j (by omega) (by omega)
  refine ⟨fun a key ha => (kept a key).trans (quota a key ha),
    fun i => (held i).move ⟨?_,?_⟩⟩
  · exact kept (8*Sys.KBootQuota.saved i) (by cases i <;> unfold QuotaKey <;> decide)
  · intro k hk
    apply kept
    right; right; right
    cases i <;> simp only [show Sys.KBootQuota.addr false = 0xc0040 from rfl,
      show Sys.KBootQuota.addr true = 0xc0047 from rfl] <;> omega

theorem saved (m : Bytes) (i : Bool) (j : Nat) (hj : j < 22) :
    word (ServicePlatformShimLive.post m) (BootInterrupt.frame i + 8*j) = word m (BootInterrupt.frame i + 8*j) := by
  apply ServicePlatformYieldState.agree
  intro a lo hi
  have bounds : (0x107000 ≤ BootInterrupt.frame i ∧ BootInterrupt.frame i + 176 ≤ 0x108ff8) ∨
      0x109000 ≤ BootInterrupt.frame i := by cases i <;> decide
  exact off m a (by omega) (by omega)

#print axioms off
#print axioms pages
#print axioms paid
#print axioms saved
end FormLang.Architecture.ServicePlatformShimFrame
