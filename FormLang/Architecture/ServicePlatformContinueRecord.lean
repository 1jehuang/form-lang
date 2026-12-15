import FormLang.Architecture.ServicePlatformSelected

namespace FormLang.Architecture.ServicePlatformContinueRecord
open Backend.X64 Backend.X64ShippedAccept BootByteWalk Sys.KBootPages
open ServicePlatformShimReturn (publish)
open ServicePlatformInvokePost renaming post → afterStores
open ServicePlatformInitBytes (byte)

open ServicePlatformExitReset (output)

/-- All four metadata words of B survive terminal dispatch byte for byte. -/
theorem kept_at {ram x scratch gf retire B lsr o e w q d v out z y m a zr}
    {p : ServiceRun.Pair staged B lsr}
    (c : ServicePlatformShim.Called ram x scratch gf retire p o e w q d v out z)
    (r : ServicePlatformInvoke.Pending p x v z y m)
    (g : ServicePlatformExitGate.Delivered ram x v out.user (publish y) (afterStores m) gf a)
    (done : ServicePlatformSelected.Selected v a zr)
    (j : Nat) (lo : 0x113008 ≤ j) (hi : j < 0x113028) : byte (output zr) j = ram j := by
  have back := c.resumed.selected
  have walk (n : Bytes) (u : Tenant) : ServicePlatformUserTextWalk.post n u j = n j := by
    apply ServicePlatformPeerFetch.off
    cases u <;> simp only [Sys.KBootPages.root] <;> omega
  have outside : ServicePlatformStepMemory.Outside j := by
    intro u l hl
    cases u <;> simp only [Sys.KBootPages.root] <;> omega
  have away : ServicePlatformYieldPaid.OutsideAt true j := by
    change (j < 0x116f18 ∨ 0x116fc8 ≤ j) ∧ (j < 0x113000 ∨ 0x113008 ≤ j) ∧ _
    omega
  rw [done.off j (by omega) (by omega) (by omega) (by omega) (by omega),
    ServicePlatformExitSample.off g.live g.normal j (by omega),
    ServicePlatformInvokePost.off _ j (by omega) (by omega), r.trace.keeps.first j (by omega),
    ServicePlatformShim.memory, ServicePlatformShimFrame.off _ j (by omega) (by omega),
    ServicePlatformRejoinPaid.post, ServicePlatformRejoinFetch.post]
  iterate 4 rw [walk]
  rw [ServicePlatformPeerEffect.frame_at false _ j outside (by omega) (by omega),
    back.live.untouched j away, back.delivered.outside j (by omega),
    ServicePlatformPeerPaid.post, walk, walk]
  exact back.delivered.resumed.setup.live.kept j (.inr (.inl (by omega)))

theorem kept {ram x scratch gf retire B lsr o e w q d v out z y m a t n yr zr}
    {p : ServiceRun.Pair staged B lsr}
    (c : ServicePlatformShim.Called ram x scratch gf retire p o e w q d v out z)
    (r : ServicePlatformInvoke.Pending p x v z y m)
    (g : ServicePlatformExitGate.Delivered ram x v out.user (publish y) (afterStores m) gf a)
    (done : ServicePlatformExitTail.Done p x v (publish y) a t n yr zr)
    (j : Nat) (lo : 0x113008 ≤ j) (hi : j < 0x113028) : byte (output zr) j = ram j :=
  kept_at c r g (ServicePlatformSelected.project g done) j lo hi

theorem record_at {initial ram x scratch gf retire B lsr o e w q d v out z y m a zr}
    {p : ServiceRun.Pair staged B lsr} (h : ServicePlatform.Handoff initial ram)
    (c : ServicePlatformShim.Called ram x scratch gf retire p o e w q d v out z)
    (r : ServicePlatformInvoke.Pending p x v z y m)
    (g : ServicePlatformExitGate.Delivered ram x v out.user (publish y) (afterStores m) gf a)
    (done : ServicePlatformSelected.Selected v a zr) :
    word (byte (output zr)) 0x113008 = 0x10d000 ∧ word (byte (output zr)) 0x113010 = 0x109000 ∧
    (word (byte (output zr)) 0x113018, BitVec.ofNat 64 (word (byte (output zr)) 0x113020)) =
      Receipt.job staged (BootTraceSample.offset true) := by
  have read (a : Nat) (lo : 0x113008 ≤ a) (hi : a+8 ≤ 0x113028) :
      word (byte (output zr)) a = Sys.KBootPages.le staged (8192 + (a - 0x101000)) 8 := by
    have eq := ServiceLoader.cold staged_receipt ram a (by omega) (by omega)
    rw [ServicePlatform.reload h] at eq
    exact (ServicePlatformYieldState.agree (fun j _ _ => kept_at c r g done j (by omega) (by omega))).trans eq
  refine ⟨?_, ?_, Eq.trans ?_ (Receipt.jobs staged_receipt).2.symm⟩
  all_goals (repeat rw [read _ (by decide) (by decide), stagedView.le]) <;> decide +kernel

theorem record {initial ram x scratch gf retire B lsr o e w q d v out z y m a t n yr zr}
    {p : ServiceRun.Pair staged B lsr} (h : ServicePlatform.Handoff initial ram)
    (c : ServicePlatformShim.Called ram x scratch gf retire p o e w q d v out z)
    (r : ServicePlatformInvoke.Pending p x v z y m)
    (g : ServicePlatformExitGate.Delivered ram x v out.user (publish y) (afterStores m) gf a)
    (done : ServicePlatformExitTail.Done p x v (publish y) a t n yr zr) :
    word (byte (output zr)) 0x113008 = 0x10d000 ∧ word (byte (output zr)) 0x113010 = 0x109000 ∧
    (word (byte (output zr)) 0x113018, BitVec.ofNat 64 (word (byte (output zr)) 0x113020)) =
      Receipt.job staged (BootTraceSample.offset true) :=
  record_at h c r g (ServicePlatformSelected.project g done)

/-- B's published root survives the second yield, A's rejoin and terminal dispatch. -/
theorem root_at {initial ram x scratch gf retire B lsr o e w q d v out z y m a zr}
    {p : ServiceRun.Pair staged B lsr} (h : ServicePlatform.Handoff initial ram)
    (c : ServicePlatformShim.Called ram x scratch gf retire p o e w q d v out z)
    (r : ServicePlatformInvoke.Pending p x v z y m)
    (g : ServicePlatformExitGate.Delivered ram x v out.user (publish y) (afterStores m) gf a)
    (done : ServicePlatformSelected.Selected v a zr) :
    word (byte (ServicePlatformExitReset.output zr)) 0x113008 = 0x10d000 :=
  (record_at h c r g done).1

theorem root {initial ram x scratch gf retire B lsr o e w q d v out z y m a t n yr zr}
    {p : ServiceRun.Pair staged B lsr} (h : ServicePlatform.Handoff initial ram)
    (c : ServicePlatformShim.Called ram x scratch gf retire p o e w q d v out z)
    (r : ServicePlatformInvoke.Pending p x v z y m)
    (g : ServicePlatformExitGate.Delivered ram x v out.user (publish y) (afterStores m) gf a)
    (done : ServicePlatformExitTail.Done p x v (publish y) a t n yr zr) :
    word (byte (ServicePlatformExitReset.output zr)) 0x113008 = 0x10d000 :=
  root_at h c r g (ServicePlatformSelected.project g done)

#print axioms kept_at
#print axioms kept
#print axioms record_at
#print axioms record
#print axioms root_at
#print axioms root
end FormLang.Architecture.ServicePlatformContinueRecord
