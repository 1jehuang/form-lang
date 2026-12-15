import FormLang.Architecture.ServicePlatformExitFrame

namespace FormLang.Architecture.ServicePlatformContinueRecord
open Backend.X64 Backend.X64ShippedAccept BootByteWalk Sys.KBootPages
open ServicePlatformShimReturn (publish)
open ServicePlatformInvokePost renaming post → afterStores
open ServicePlatformInitBytes (byte)

/-- B's published root survives the second yield, A's rejoin and terminal dispatch. -/
theorem root {initial ram x scratch gf retire B lsr o e w q d v out z y m a t n yr zr}
    {p : ServiceRun.Pair staged B lsr} (h : ServicePlatform.Handoff initial ram)
    (c : ServicePlatformShim.Called ram x scratch gf retire p o e w q d v out z)
    (r : ServicePlatformInvoke.Pending p x v z y m)
    (g : ServicePlatformExitGate.Delivered ram x v out.user (publish y) (afterStores m) gf a)
    (done : ServicePlatformExitTail.Done p x v (publish y) a t n yr zr) :
    word (byte (ServicePlatformExitReset.output zr)) 0x113008 = 0x10d000 := by
  have back := c.resumed.selected
  refine Eq.trans (ServicePlatformYieldState.agree ?_) (back.delivered.resumed.setup.live.kept.root h)
  intro j lo hi
  have walk (n : Bytes) (u : Tenant) : ServicePlatformUserTextWalk.post n u j = n j := by
    apply ServicePlatformPeerFetch.off
    cases u <;> simp only [Sys.KBootPages.root] <;> omega
  have outside : ServicePlatformStepMemory.Outside j := by
    intro u l hl
    cases u <;> simp only [Sys.KBootPages.root] <;> omega
  have away : ServicePlatformYieldPaid.OutsideAt true j := by
    change (j < 0x116f18 ∨ 0x116fc8 ≤ j) ∧ (j < 0x113000 ∨ 0x113008 ≤ j) ∧ _
    omega
  rw [ServicePlatformExitFrame.off g done j (by omega) (by omega) (by omega),
    ServicePlatformExitSample.off g.live g.normal j (by omega),
    ServicePlatformInvokePost.off _ j (by omega) (by omega), r.trace.keeps j (by omega),
    ServicePlatformShim.memory, ServicePlatformShimFrame.off _ j (by omega) (by omega),
    ServicePlatformRejoinPaid.post, ServicePlatformRejoinFetch.post]
  iterate 4 rw [walk]
  rw [ServicePlatformPeerEffect.frame_at false _ j outside (by omega) (by omega),
    back.live.untouched j away, back.delivered.outside j (by omega),
    ServicePlatformPeerPaid.post, walk, walk]
  rfl

#print axioms root
end FormLang.Architecture.ServicePlatformContinueRecord
