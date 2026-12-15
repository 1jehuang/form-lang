import FormLang.Architecture.ServicePlatformShim

namespace FormLang.Architecture.ServicePlatformShimSafe
open Backend.X64 Backend.X64ShippedAccept BootByteWalk
open Sys.X86Trap (St)
open ServicePlatformFirstResume (Output)
open ServicePlatformIntRun (Event)
open ServicePlatformInitBytes (byte)
open ServicePlatformShimWarm (user userAt)
open ServicePlatformRejoinPaid renaming post → afterFetch
open ServicePlatformShimLive (data dataAt postAt Live)
open ServicePlatformShimHeader (one oneAt)
open Sys.KBootPages (Tenant root)
open ServicePlatformShimStep (Path)
open ServicePlatformShim (Called memory)
open ServiceLoaderTrace (QuotaKey)

variable {ram : Bytes} {x w v z : XSt} {B : Nat} {lsr gf : Nat → Nat}
  {retire : BootInterrupt.Hook} {scratch : St} {p : ServiceRun.Pair staged B lsr}
  {o q out : Output} {e d : Event}

/-- Through CALL, only this tenant's tables and return slot may change. -/
theorem safe_at (t : Tenant) {out m z} (live : Live (userAt t out m) m t)
    (tr : ServicePlatformShimTrace.Trace out m z t) {pc y b j}
    (pre : Path 0x200006 (oneAt t (userAt t out m) m) (dataAt t m) pc y b j) (le : j ≤ 11) :
    b = (if j = 11 then postAt t m else dataAt t m) ∧
    (∀ a, (a < root t*4096 ∨ root t*4096+16384 ≤ a) →
      (a < Guest.Shim.slotPA t ∨ Guest.Shim.slotPA t+8 ≤ a) → b a = m a) ∧
    (∀ i k, k < 22 → word b (BootInterrupt.frame i+8*k) = word m (BootInterrupt.frame i+8*k)) ∧
    ∀ i, Sys.KBootQuota.Held (ServicePlatformIntQuota.view m) i 1 false →
      Sys.KBootQuota.Held (ServicePlatformIntQuota.view b) i 1 false := by
  have eq : b = if j = 11 then postAt t m else dataAt t m := by
    split
    · subst j
      exact (ServicePlatformShimCuts.unique pre tr.steps).2.2
    · exact (ServicePlatformShimPrefix.before_at t live pre (by omega)).1
  have off (a : Nat) (tab : a < root t*4096 ∨ root t*4096+16384 ≤ a)
      (slot : a < Guest.Shim.slotPA t ∨ Guest.Shim.slotPA t+8 ≤ a) : b a = m a := by
    rw [eq]
    split
    · exact ServicePlatformShimFrame.off_at t m a tab slot
    · exact ServicePlatformShimData.off m t a tab
  refine ⟨eq,off,?_,?_⟩
  · intro i k hk
    apply ServicePlatformYieldState.agree
    intro a lo hi
    have bounds : (BootInterrupt.frame i + 176 ≤ root t*4096 ∨
        root t*4096+16384 ≤ BootInterrupt.frame i) ∧
        (BootInterrupt.frame i + 176 ≤ Guest.Shim.slotPA t ∨
        Guest.Shim.slotPA t+8 ≤ BootInterrupt.frame i) := by cases t <;> cases i <;> decide
    exact off a (by omega) (by omega)
  · have kept (a : Nat) (key : QuotaKey a) : word b a = word m a := by
      apply ServicePlatformYieldState.agree
      intro r lo hi
      unfold QuotaKey at key
      apply off <;> cases t <;> simp only [root, Guest.Shim.slotPA] <;> omega
    intro i held
    refine held.move ⟨?_,?_⟩
    · exact kept (8*Sys.KBootQuota.saved i) (by cases i <;> unfold QuotaKey <;> decide)
    · intro k hk
      apply kept
      right; right; right
      cases i <;> simp only [show Sys.KBootQuota.addr false = 0xc0040 from rfl,
        show Sys.KBootQuota.addr true = 0xc0047 from rfl] <;> omega

/-- Every suffix cut preserves both saved frames and both live quota ledgers. -/
theorem safe (c : Called ram x scratch gf retire p o e w q d v out z) {pc y b j} :
    let m := afterFetch (byte v)
    Path 0x200006 (one (user out m) m) (data m) pc y b j → j ≤ 11 →
    b = (if j = 11 then memory v else data m) ∧
    (∀ a, (a < 0x103000 ∨ 0x107000 ≤ a) → (a < 0x108ff8 ∨ 0x109000 ≤ a) → b a = m a) ∧
    (∀ i t, t < 22 → word b (BootInterrupt.frame i+8*t) = word (byte v) (BootInterrupt.frame i+8*t)) ∧
    ∀ i, Sys.KBootQuota.Held (ServicePlatformIntQuota.view b) i 1 false := by
  intro m pre le
  obtain ⟨eq,off,saved,held⟩ := safe_at .a (ServicePlatformShimLive.start c.resumed c.pages)
    c.trace pre le
  exact ⟨eq,off,fun i k hk => (saved i k hk).trans (c.resumed.saved i k hk),
    fun i => held i (c.resumed.held i)⟩

#print axioms safe_at
#print axioms safe
end FormLang.Architecture.ServicePlatformShimSafe
