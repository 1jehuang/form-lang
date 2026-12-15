import FormLang.Architecture.ServicePlatformPeer

namespace FormLang.Architecture.ServicePlatformSecondPaid
open Backend.X64 Backend.X64ShippedAccept BootByteWalk
open ServiceLoaderTrace (QuotaKey)
open ServicePlatformInitBytes (byte)

/-- Arbitrary writes confined to B's gate frame preserve the paid ledger,
both admissions and A's saved context in the same memory. -/
theorem paid {ram x scratch gf retire B lsr o e w q n} {p : ServiceRun.Pair staged B lsr}
    (r : ServicePlatformPeer.Resumed ram x scratch gf retire p o e w q)
    (off : ∀ a, a < 0x116fc8 ∨ 0x117000 ≤ a → n a = ServicePlatformPeerPaid.post (byte w) a) :
    (∀ a, QuotaKey a → a%8 = 0 → word n a = x.m.mem a) ∧
    (∀ i, Sys.KBootQuota.Held (ServicePlatformIntQuota.view n) i 1 false) ∧
    (∀ j, j < 22 → word n (0x10cf50+8*j) = word (byte w) (0x10cf50+8*j)) := by
  have kept (a : Nat) (key : QuotaKey a) :
      word n a = word (ServicePlatformPeerPaid.post (byte w)) a := by
    apply ServicePlatformYieldState.agree
    intro j lo hi
    unfold QuotaKey at key
    exact off j (by omega)
  refine ⟨fun a key ha => (kept a key).trans (r.quota a key ha),
    fun i => (r.held i).move ⟨?_,?_⟩, fun j hj => Eq.trans ?_ (r.saved j hj)⟩
  · exact kept (8*Sys.KBootQuota.saved i) (by cases i <;> unfold QuotaKey <;> decide)
  · intro k hk
    apply kept
    right; right; right
    cases i <;> simp only [show Sys.KBootQuota.addr false = 0xc0040 from rfl,
      show Sys.KBootQuota.addr true = 0xc0047 from rfl] <;> omega
  · apply ServicePlatformYieldState.agree
    intro a lo hi
    exact off a (by omega)

#print axioms paid
end FormLang.Architecture.ServicePlatformSecondPaid
