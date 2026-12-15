import FormLang.Architecture.ServicePlatformExitGate

namespace FormLang.Architecture.ServicePlatformSettleBytes
open Backend.X64 Backend.X64ShippedAccept BootByteWalk Sys.KBootPages
open ServicePlatformInitBytes (byte)
open ServicePlatformShim (Called memory)
open ServicePlatformRun (Started)

variable {initial ram b m : Bytes} {x w v z y : XSt} {mode : ServiceModeSwitch.Input}
  {B k : Nat} {lsr gf : Nat → Nat} {retire : BootInterrupt.Hook}
  {scratch : Sys.X86Trap.St} {p : ServiceRun.Pair staged B lsr}
  {o q out : ServicePlatformFirstResume.Output} {e d : ServicePlatformIntRun.Event}
  {ts : List Tenant} {t : Tenant}

open ServicePlatformInvokePost renaming post → afterStores
open ServicePlatformInvoke (Pending)

private theorem untouched (ts : List Tenant) (m : Bytes) (a : Nat)
    (outside : ServicePlatformStepMemory.Outside a) :
    ServicePlatformStepMarks.marks ts m a = m a := by
  induction ts generalizing m with
  | nil => rfl
  | cons t ts ih =>
    refine (ih (ServiceSupervisor.postRam m t)).trans ?_
    let base := Sys.KBootPages.root t * 4096
    change access (access (access m base) (base + 4096)) (base + 8192) a = m a
    simp only [base, access, mark,
      ite_eq_right (show a ≠ Sys.KBootPages.root t * 4096 + 8192 from outside t 2 (by decide)),
      ite_eq_right (show a ≠ Sys.KBootPages.root t * 4096 + 4096 from outside t 1 (by decide)),
      ite_eq_right (show a ≠ Sys.KBootPages.root t * 4096 by simpa using outside t 0 (by decide))]

private theorem walk (a : Nat) (lo : 0x117000 ≤ a) (n : Bytes) (u : Tenant) :
    ServicePlatformUserTextWalk.post n u a = n a := by
  apply ServicePlatformPeerFetch.off
  cases u <;> simp only [root] <;> omega

private theorem high (r : Pending p x v z y m) (a : Nat) (lo : 0x117000 ≤ a) :
    afterStores m a = ServicePlatformPeerEffect.finalRamAt false (byte v) a := by
  rw [ServicePlatformInvokePost.off _ a (by omega) (by omega), r.trace.keeps.first a (by omega),
    memory, ServicePlatformShimFrame.off _ a (by omega) (by omega),
    ServicePlatformRejoinPaid.post, ServicePlatformRejoinFetch.post]
  iterate 4 rw [walk a lo]

theorem kept {a : ServicePlatformIntRun.Event} (h : ServicePlatform.Handoff initial ram)
    (start : Started ram mode scratch gf retire p x k)
    (c : Called ram x scratch gf retire p o e w q d v out z)
    (r : Pending p x v z y m)
    (ret : ServicePlatformFirstEntry.Returned t x b scratch o)
    (same : ∀ a, ServicePlatform.reserved a → b a = ServicePlatformUserSeed.backing ram
      (ServicePlatformStepMarks.marks ts (byte x)) a)
    (g : ServicePlatformExitGate.Delivered ram x v out.user (ServicePlatformShimReturn.publish y)
      (afterStores m) gf a)
    (j : Nat) (lo : 0x117000 ≤ j) (hi : j < 0x117c39) : a.ram j = ram j := by
  have outside : ServicePlatformStepMemory.Outside j := by
    intro u l hl
    cases u <;> simp only [root] <;> omega
  have away : ServicePlatformYieldPaid.OutsideAt true j := by
    change (j < 0x116f18 ∨ 0x116fc8 ≤ j) ∧ (j < 0x113000 ∨ 0x113008 ≤ j) ∧ _
    omega
  have back := c.resumed.selected
  have s := back.delivered.resumed.selected
  rw [ServicePlatformExitSample.off g.live g.normal j (by omega), high r j lo, ServicePlatformPeerEffect.frame_at false _ j outside (by omega) (by omega),
    back.live.untouched j away, back.delivered.outside j (by omega),
    ServicePlatformPeerPaid.post, walk j lo, walk j lo,
    ServicePlatformPeerEffect.frame _ j outside (by omega) (by omega),
    s.live.outside j (by unfold ServicePlatformYieldPaid.Outside; omega),
    s.delivered.outside j (by omega), ServicePlatformFirst.afterFetch, walk j lo, walk j lo,
    ret.bytes, ServicePlatformFirstEffect.frame _ _ j outside (by omega) (by omega),
    same j (by unfold ServicePlatform.reserved; omega),
    ServicePlatformUserSeed.unchanged _ _ _ (by omega) (by omega) (by omega), untouched _ _ _ outside]
  have f := (start.connected h).1.returned.frame
  let q := j - j % 8
  refine ServicePlatformInitBytes.readback ram x j ((f q ?_).trans ?_)
  · unfold ServicePlatformInitABI.Keep q
    omega
  refine ((ServicePlatformInitWarm.ready h).frame q (by unfold q; omega)).trans ?_
  have eq : (ServicePlatformCall.after ram).m.mem q =
      if q = 0x10cf48 then 0x10011b else word ram q := congrFun (ServicePlatformCall.issued h).mem q
  exact eq.trans (ite_eq_right (show q ≠ 0x10cf48 by unfold q; omega))

#print axioms kept
end FormLang.Architecture.ServicePlatformSettleBytes
