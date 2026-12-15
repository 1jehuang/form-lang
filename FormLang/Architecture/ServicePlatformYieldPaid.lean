import FormLang.Architecture.ServicePlatformYieldState

namespace FormLang.Architecture.ServicePlatformYieldPaid
open Backend.X64 Backend.X64ShippedAccept BootByteWalk
open ServiceLoaderTrace (QuotaKey)

def Outside (a : Nat) : Prop :=
  (a < 0x10cf18 ∨ 0x10cfc8 ≤ a) ∧ (a < 0x109000 ∨ 0x109008 ≤ a) ∧
  (a < 0x101130 ∨ 0x101138 ≤ a)

theorem exterior {a} (h : ¬ ServicePlatform.reserved a) : Outside a := by
  unfold ServicePlatform.reserved at h
  unfold Outside
  omega

theorem paid {ram x scratch gf retire B lsr o e} {m : Bytes}
    {p : ServiceRun.Pair staged B lsr}
    (d : ServicePlatformInt.Delivered ram x scratch gf retire p o e)
    (same : ∀ a, Outside a → m a = e.ram a) :
    (∀ a, QuotaKey a → a%8 = 0 → word m a = x.m.mem a) ∧
    ∀ i, Sys.KBootQuota.Held (ServicePlatformIntQuota.view m) i 1 false := by
  have kept (a : Nat) (key : QuotaKey a) : word m a = word e.ram a := by
    apply ServicePlatformYieldState.agree
    intro j lo hi
    apply same
    unfold QuotaKey at key
    unfold Outside
    omega
  refine ⟨fun a key ha => (kept a key).trans (d.quota a key ha),
    fun i => (d.held i).move ⟨?_,?_⟩⟩
  · exact kept (8*Sys.KBootQuota.saved i) (by cases i <;> unfold QuotaKey <;> decide)
  · intro k hk
    apply kept
    right; right; right
    cases i <;> simp only [show Sys.KBootQuota.addr false = 0xc0040 from rfl,
      show Sys.KBootQuota.addr true = 0xc0047 from rfl] <;> omega

#print axioms exterior
#print axioms paid
end FormLang.Architecture.ServicePlatformYieldPaid
