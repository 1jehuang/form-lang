import FormLang.Architecture.ServicePlatformExitRun

namespace FormLang.Architecture.ServicePlatformExitPeer
open Backend.X64 Backend.X64ShippedAccept BootByteWalk Sys.KBootPages
open ServicePlatformShimReturn (publish)
open ServicePlatformInvokePost renaming post → afterStores

/-- B's published slot survives A's rejoin, stores and interrupt frame. -/
theorem slot {ram x scratch gf retire B lsr o e w q d v out z y m} {p : ServiceRun.Pair staged B lsr}
    (c : ServicePlatformShim.Called ram x scratch gf retire p o e w q d v out z)
    (r : ServicePlatformInvoke.Pending p x v z y m) :
    word (ServicePlatformIntFrame.exited (afterStores m)
      (ServicePlatformExitRun.user out.user (publish y) 0x200044)) 0x113000 = 0x113000 := by
  have s := c.resumed.selected.live
  refine Eq.trans (ServicePlatformYieldState.agree ?_) ((s.aligned _ rfl).trans s.image.slot)
  intro a lo hi
  have walk (n : Bytes) (u : Tenant) : ServicePlatformUserTextWalk.post n u a = n a := by
    apply ServicePlatformPeerFetch.off
    cases u <;> simp only [root] <;> omega
  have outside : ServicePlatformStepMemory.Outside a := by
    intro u l hl
    cases u <;> simp only [root] <;> omega
  rw [ServicePlatformIntFrame.exit_off_at false _ (u := ServicePlatformExitRun.user out.user
        (publish y) 0x200044) c.resumed.returned.top a (Or.inr (by change 0x10d000 ≤ a; omega)),
    ServicePlatformInvokePost.off _ a (by omega) (by omega), r.trace.keeps.first a (by omega),
    ServicePlatformShim.memory, ServicePlatformShimFrame.off _ a (by omega) (by omega),
    ServicePlatformRejoinPaid.post, ServicePlatformRejoinFetch.post]
  iterate 4 rw [walk]
  exact ServicePlatformPeerEffect.frame_at false _ a outside (by omega) (by omega)

/-- The terminal dispatch selects B and clears A, before any resume. -/
theorem selected {irq u a b : XSt} {k : Nat} (rd : BootExitToReset.Ready false irq u)
    (eff : Scrub.Low.Result .a u a) (br : ServiceDispatch.Branch false a b k)
    (live : irq.m.mem 0x113000 = 0x113000) :
    (BootCallSite.reload BootCallSite.service b).r 0 = 0x113000 ∧
    BootCallSite.nextPC BootCallSite.service b = BootCallSite.service.resumePC ∧
    (BootCallSite.reload BootCallSite.service b).m.mem 0x109000 = 0 := by
  have peer : a.m.mem 0x113000 = 0x113000 := by
    rw [eff.frame _ (by unfold Scrub.Low.outside; decide) (by intro i hi; simp only [Scrub.Low.first, root]; omega),
      rd.rest _ (by unfold BootExitToReset.Outside; decide), live]
  refine ⟨br.selected.trans peer, ?_, br.dead⟩
  rw [br.pc, ite_eq_right]
  change a.m.mem 0x113000 ≠ 0
  rw [peer]; decide

#print axioms slot
#print axioms selected
end FormLang.Architecture.ServicePlatformExitPeer
