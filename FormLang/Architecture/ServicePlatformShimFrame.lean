import FormLang.Architecture.ServicePlatformShimLive

namespace FormLang.Architecture.ServicePlatformShimFrame
open Backend.X64 Backend.X64ShippedAccept BootByteWalk
open ServiceLoaderTrace (QuotaKey)
open Sys.KBootPages
open ServicePlatformShimLive (dataAt postAt Requests)
open ServicePlatformShimPages (Pages)

theorem off_at (t : Tenant) (m : Bytes) (a : Nat)
    (tab : a < root t*4096 ∨ root t*4096+16384 ≤ a)
    (sep : a < Guest.Shim.slotPA t ∨ Guest.Shim.slotPA t + 8 ≤ a) : postAt t m a = m a :=
  (ServicePlatformShimStack.off (dataAt t m) t 0x200039 a tab sep).trans
    (ServicePlatformShimData.off m t a tab)

theorem off (m : Bytes) (a : Nat) (tab : a < 0x103000 ∨ 0x107000 ≤ a)
    (slot : a < 0x108ff8 ∨ 0x109000 ≤ a) : ServicePlatformShimLive.post m a = m a :=
  off_at .a m a tab slot

theorem pages_at {t m} (h : Requests t m) : Requests t (postAt t m) := by
  apply h.keep
  intro u a _ lo hi
  apply off_at <;> cases t <;> cases u <;>
    simp only [Placement.dataPA, Guest.Shim.slotPA, root] at lo hi ⊢ <;> omega

theorem pages {m} (p : Pages m) : Pages (ServicePlatformShimLive.post m) :=
  fun u => pages_at (t := .a) (m := m) (fun v _ => p v) u (.inl rfl)

theorem clean {m : Bytes} (h : ∀ j, privateByte .a j → m j = 0) :
    ∀ j, privateByte .a j → postAt .b m j = 0 := by
  intro j hj
  refine (off_at .b m j ?_ ?_).trans (h j hj) <;>
    simp only [privateByte, Guest.Shim.slotPA, root] at hj ⊢ <;> omega

private theorem kept (t : Tenant) (m : Bytes) (a : Nat) (key : QuotaKey a) :
    word (postAt t m) a = word m a := by
  apply ServicePlatformYieldState.agree
  intro j lo hi
  unfold QuotaKey at key
  apply off_at <;> cases t <;> simp only [Guest.Shim.slotPA, root] <;> omega

theorem held_at {t : Tenant} {m i}
    (h : Sys.KBootQuota.Held (ServicePlatformIntQuota.view m) i 1 false) :
    Sys.KBootQuota.Held (ServicePlatformIntQuota.view (postAt t m)) i 1 false := by
  refine h.move ⟨?_, ?_⟩
  · exact kept t m (8*Sys.KBootQuota.saved i) (by cases i <;> unfold QuotaKey <;> decide)
  · intro k hk
    apply kept t m
    right; right; right
    cases i <;> simp only [show Sys.KBootQuota.addr false = 0xc0040 from rfl,
      show Sys.KBootQuota.addr true = 0xc0047 from rfl] <;> omega

theorem paid {m : Bytes} {x : XSt}
    (quota : ∀ a, QuotaKey a → a%8 = 0 → word m a = x.m.mem a)
    (held : ∀ i, Sys.KBootQuota.Held (ServicePlatformIntQuota.view m) i 1 false) :
    (∀ a, QuotaKey a → a%8 = 0 → word (ServicePlatformShimLive.post m) a = x.m.mem a) ∧
    ∀ i, Sys.KBootQuota.Held (ServicePlatformIntQuota.view (ServicePlatformShimLive.post m)) i 1 false :=
  ⟨fun a key ha => (kept .a m a key).trans (quota a key ha),
    fun i => held_at (t := .a) (held i)⟩

theorem saved (m : Bytes) (i : Bool) (j : Nat) (hj : j < 22) :
    word (ServicePlatformShimLive.post m) (BootInterrupt.frame i + 8*j) = word m (BootInterrupt.frame i + 8*j) := by
  apply ServicePlatformYieldState.agree
  intro a lo hi
  have bounds : (0x107000 ≤ BootInterrupt.frame i ∧ BootInterrupt.frame i + 176 ≤ 0x108ff8) ∨
      0x109000 ≤ BootInterrupt.frame i := by cases i <;> decide
  exact off m a (by omega) (by omega)

#print axioms off_at
#print axioms pages_at
#print axioms held_at
#print axioms clean
#print axioms off
#print axioms pages
#print axioms paid
#print axioms saved
end FormLang.Architecture.ServicePlatformShimFrame
