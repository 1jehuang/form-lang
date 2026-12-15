import FormLang.Architecture.ServicePlatformInvokePost

namespace FormLang.Architecture.ServicePlatformInvokeKeep
open Backend.X64 Backend.X64ShippedAccept BootByteWalk
open ServiceLoaderTrace (QuotaKey)

def Protected (a : Nat) :=
  (a < 0x107000 ∧ a ≠ 0x106008) ∨ (0x107010 ≤ a ∧ a < 0x108fc8) ∨ 0x108ff8 ≤ a

theorem off {m n} (h : ServicePlatformInvokeStep.Keeps m n) (a : Nat) (ok : Protected a) :
    n a = m a ∧ ServicePlatformInvokePost.post n a = m a := by
  unfold Protected at ok
  have eq := h.first a (by omega)
  exact ⟨eq, (ServicePlatformInvokePost.off n a (by omega) (by omega)).trans eq⟩

theorem retain {m n : Bytes} {x v : XSt} (sep : ∀ a, Protected a → n a = m a)
    (q : ∀ a, QuotaKey a → a%8 = 0 → word m a = x.m.mem a)
    (held : ∀ i, Sys.KBootQuota.Held (ServicePlatformIntQuota.view m) i 1 false)
    (saved : ∀ i j, j < 22 → word m (BootInterrupt.frame i + 8*j) =
      word (ServicePlatformInitBytes.byte v) (BootInterrupt.frame i + 8*j)) :
    (∀ a, QuotaKey a → a%8 = 0 → word n a = x.m.mem a) ∧
    (∀ i, Sys.KBootQuota.Held (ServicePlatformIntQuota.view n) i 1 false) ∧
    (∀ i j, j < 22 → word n (BootInterrupt.frame i + 8*j) =
      word (ServicePlatformInitBytes.byte v) (BootInterrupt.frame i + 8*j)) ∧
    (∀ a, Sys.KBootPages.privateByte .b a → n a = m a) ∧
    word n 0x108ff8 = word m 0x108ff8 := by
  have kept (a : Nat) (key : QuotaKey a) : word n a = word m a := by
    apply ServicePlatformYieldState.agree
    intro j lo hi
    unfold QuotaKey at key
    exact sep j (by unfold Protected; omega)
  refine ⟨fun a key ha => (kept a key).trans (q a key ha),
    fun i => (held i).move ⟨?_,?_⟩, ?_, ?_, ?_⟩
  · exact kept (8*Sys.KBootQuota.saved i) (by cases i <;> unfold QuotaKey <;> decide)
  · intro k hk
    apply kept
    right; right; right
    cases i <;> simp only [show Sys.KBootQuota.addr false = 0xc0040 from rfl,
      show Sys.KBootQuota.addr true = 0xc0047 from rfl] <;> omega
  · intro i j hj
    refine Eq.trans ?_ (saved i j hj)
    apply ServicePlatformYieldState.agree
    intro a lo hi
    have lower : 0x108ff8 ≤ BootInterrupt.frame i := by cases i <;> decide
    exact sep a (.inr (.inr (by omega)))
  · intro a ha
    have lower : 0x108ff8 ≤ (Sys.KBootPages.root .b + 4)*4096 := by decide
    exact sep a (.inr (.inr (Nat.le_trans lower ha.1)))
  · apply ServicePlatformYieldState.agree
    exact fun a lo _ => sep a (.inr (.inr lo))

#print axioms off
#print axioms retain
end FormLang.Architecture.ServicePlatformInvokeKeep
