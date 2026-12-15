import FormLang.Architecture.ServicePlatformSelected
import FormLang.Architecture.ServicePlatformContinueKeep
import FormLang.Architecture.ServicePlatformContinueRecord

namespace FormLang.Architecture.ServicePlatformContinueGuard
open Backend.X64 Backend.X64ShippedAccept BootByteWalk Sys.KBootPages
open ServicePlatformShimReturn (publish)
open ServicePlatformInvokePost renaming post → afterStores
open ServicePlatformInitBytes (byte)
open ServicePlatformExitReset (output)
open ServicePlatformContinueKeep (memory)

private theorem keep (zr : XSt) (k : Nat)
    (slot : k = 0x109000 ∨ 0x113008 ≤ k) :
    word (memory zr) k = word (byte (output zr)) k := by
  apply ServicePlatformYieldState.agree
  intro j lo hi
  have outside : ServicePlatformStepMemory.Outside j := by
    intro t l hl
    cases t <;> simp only [root] <;> omega
  have h := ServicePlatformContinuePaid.frame (byte (output zr)) j outside (by omega) (by omega)
  refine (ServicePlatformShimFrame.off_at .b _ j ?_ ?_).trans
    ((h.resolve_left (by omega)).resolve_left (by omega)) <;>
    simp only [Guest.Shim.slotPA, root] <;> omega

theorem record_at {initial ram x scratch gf retire B lsr o e w q d v out z y m a zr}
    {p : ServiceRun.Pair staged B lsr} (h : ServicePlatform.Handoff initial ram)
    (c : ServicePlatformShim.Called ram x scratch gf retire p o e w q d v out z)
    (r : ServicePlatformInvoke.Pending p x v z y m)
    (g : ServicePlatformExitGate.Delivered ram x v out.user (publish y) (afterStores m) gf a)
    (done : ServicePlatformSelected.Selected v a zr) :
    word (memory zr) 0x113008 = 0x10d000 ∧ word (memory zr) 0x113010 = 0x109000 ∧
    (word (memory zr) 0x113018, BitVec.ofNat 64 (word (memory zr) 0x113020)) =
      Receipt.job staged (BootTraceSample.offset true) := by
  simp only [keep zr 0x113008 (by decide), keep zr 0x113010 (by decide),
    keep zr 0x113018 (by decide), keep zr 0x113020 (by decide)]
  exact ServicePlatformContinueRecord.record_at h c r g done

theorem record {initial ram x scratch gf retire B lsr o e w q d v out z y m a t n yr zr}
    {p : ServiceRun.Pair staged B lsr} (h : ServicePlatform.Handoff initial ram)
    (c : ServicePlatformShim.Called ram x scratch gf retire p o e w q d v out z)
    (r : ServicePlatformInvoke.Pending p x v z y m)
    (g : ServicePlatformExitGate.Delivered ram x v out.user (publish y) (afterStores m) gf a)
    (done : ServicePlatformExitTail.Done p x v (publish y) a t n yr zr) :
    word (memory zr) 0x113008 = 0x10d000 ∧ word (memory zr) 0x113010 = 0x109000 ∧
    (word (memory zr) 0x113018, BitVec.ofNat 64 (word (memory zr) 0x113020)) =
      Receipt.job staged (BootTraceSample.offset true) :=
  record_at h c r g (ServicePlatformSelected.project g done)

theorem dead_at {initial ram x scratch gf retire B lsr o e w q d v out z y m a zr}
    {p : ServiceRun.Pair staged B lsr} (_h : ServicePlatform.Handoff initial ram)
    (_c : ServicePlatformShim.Called ram x scratch gf retire p o e w q d v out z)
    (_r : ServicePlatformInvoke.Pending p x v z y m)
    (_g : ServicePlatformExitGate.Delivered ram x v out.user (publish y) (afterStores m) gf a)
    (done : ServicePlatformSelected.Selected v a zr) :
    word (memory zr) 0x109000 = 0 := by
  rw [keep zr _ (.inl rfl)]
  exact ServicePlatformInitBytes.word_eq (ram := fun _ => 0) (t := output zr)
    (p := 0x109000) (by decide) done.dead

theorem dead {initial ram x scratch gf retire B lsr o e w q d v out z y m a t n yr zr}
    {p : ServiceRun.Pair staged B lsr} (_h : ServicePlatform.Handoff initial ram)
    (_c : ServicePlatformShim.Called ram x scratch gf retire p o e w q d v out z)
    (_r : ServicePlatformInvoke.Pending p x v z y m)
    (_g : ServicePlatformExitGate.Delivered ram x v out.user (publish y) (afterStores m) gf a)
    (done : ServicePlatformExitTail.Done p x v (publish y) a t n yr zr) :
    word (memory zr) 0x109000 = 0 :=
  dead_at _h _c _r _g (ServicePlatformSelected.project _g done)

theorem state {B lsr} {p : ServiceRun.Pair staged B lsr} {v zr a scratch b}
    (r : ServicePlatformContinueEntry.Resumed p v zr a scratch b) :
    word (memory zr) 0x1010c4 = 0x117000 ∧ word (memory zr) 0x101128 = 0x113000 := by
  have low (k : Nat) (hk : k + 8 ≤ 0x103000) : word (memory zr) k = word b.ram k := by
    rw [r.returned.bytes]
    apply ServicePlatformYieldState.agree
    intro j lo hi
    have walk (m : Bytes) : ServicePlatformUserTextWalk.post m .b j = m j := by
      apply ServicePlatformPeerFetch.off
      simp only [root]
      omega
    unfold memory ServicePlatformContinuePaid.post ServicePlatformRejoinFetch.post
    rw [ServicePlatformShimFrame.off_at, walk, walk, walk, walk] <;>
      simp only [Guest.Shim.slotPA, root] <;> omega
  rw [low _ (by decide), low 0x101128 (by decide)]
  exact ⟨r.returned.tss, r.returned.current⟩

#print axioms record_at
#print axioms record
#print axioms dead_at
#print axioms dead
#print axioms state
end FormLang.Architecture.ServicePlatformContinueGuard
