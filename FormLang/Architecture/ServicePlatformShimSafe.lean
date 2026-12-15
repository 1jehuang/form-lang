import FormLang.Architecture.ServicePlatformShim

namespace FormLang.Architecture.ServicePlatformShimSafe
open Backend.X64 Backend.X64ShippedAccept BootByteWalk
open Sys.X86Trap (St)
open ServicePlatformFirstResume (Output)
open ServicePlatformIntRun (Event)
open ServicePlatformInitBytes (byte)
open ServicePlatformShimWarm (user)
open ServicePlatformRejoinPaid renaming post → afterFetch
open ServicePlatformShimLive (data)
open ServicePlatformShimHeader (one)
open ServicePlatformShimStep (Path)
open ServicePlatformShim (Called memory)
open ServiceLoaderTrace (QuotaKey)

variable {ram : Bytes} {x w v z : XSt} {B : Nat} {lsr gf : Nat → Nat}
  {retire : BootInterrupt.Hook} {scratch : St} {p : ServiceRun.Pair staged B lsr}
  {o q out : Output} {e d : Event}

/-- Every suffix cut preserves both saved frames and both live quota ledgers. -/
theorem safe (c : Called ram x scratch gf retire p o e w q d v out z) {pc y b j} :
    let m := afterFetch (byte v)
    Path 0x200006 (one (user out m) m) (data m) pc y b j → j ≤ 11 →
    b = (if j = 11 then memory v else data m) ∧
    (∀ a, (a < 0x103000 ∨ 0x107000 ≤ a) → (a < 0x108ff8 ∨ 0x109000 ≤ a) → b a = m a) ∧
    (∀ i t, t < 22 → word b (BootInterrupt.frame i+8*t) = word (byte v) (BootInterrupt.frame i+8*t)) ∧
    ∀ i, Sys.KBootQuota.Held (ServicePlatformIntQuota.view b) i 1 false := by
  intro m pre le
  have eq : b = if j = 11 then memory v else data m := by
    split
    · subst j
      exact (ServicePlatformShimCuts.unique pre c.trace.steps).2.2
    · exact (ServicePlatformShimPrefix.before (ServicePlatformShimLive.start c.resumed c.pages)
        pre (by omega)).1
  have off (a : Nat) (tab : a < 0x103000 ∨ 0x107000 ≤ a)
      (slot : a < 0x108ff8 ∨ 0x109000 ≤ a) : b a = m a := by
    rw [eq]
    split
    · exact ServicePlatformShimFrame.off m a tab slot
    · exact ServicePlatformShimData.off m .a a tab
  refine ⟨eq,off,?_,?_⟩
  · intro i t ht
    refine Eq.trans ?_ (c.resumed.saved i t ht)
    apply ServicePlatformYieldState.agree
    intro a lo hi
    have bounds : (0x107000 ≤ BootInterrupt.frame i ∧ BootInterrupt.frame i + 176 ≤ 0x108ff8) ∨
        0x109000 ≤ BootInterrupt.frame i := by cases i <;> decide
    exact off a (by omega) (by omega)
  · have kept (a : Nat) (key : QuotaKey a) : word b a = word m a := by
      apply ServicePlatformYieldState.agree
      intro r lo hi
      unfold QuotaKey at key
      exact off r (by omega) (by omega)
    intro i
    refine (c.resumed.held i).move ⟨?_,?_⟩
    · exact kept (8*Sys.KBootQuota.saved i) (by cases i <;> unfold QuotaKey <;> decide)
    · intro k hk
      apply kept
      right; right; right
      cases i <;> simp only [show Sys.KBootQuota.addr false = 0xc0040 from rfl,
        show Sys.KBootQuota.addr true = 0xc0047 from rfl] <;> omega

#print axioms safe
end FormLang.Architecture.ServicePlatformShimSafe
