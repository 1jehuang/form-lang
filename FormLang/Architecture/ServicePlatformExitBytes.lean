import FormLang.Architecture.ServicePlatformInvoke

namespace FormLang.Architecture.ServicePlatformExitBytes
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

def Key (a : Nat) := (0x100000 ≤ a ∧ a < 0x101000) ∨
  (0x101010 ≤ a ∧ a < 0x1010b8 ∧ (a < 0x10109a ∨ 0x1010a0 ≤ a)) ∨ (0x102810 ≤ a ∧ a < 0x102820)

private theorem walk (a : Nat) (lo : a < 0x103000) (n : Bytes) (u : Tenant) :
    ServicePlatformUserTextWalk.post n u a = n a := by
  apply ServicePlatformPeerFetch.off
  cases u <;> simp only [root] <;> omega

private theorem low (r : Pending p x v z y m) (a : Nat) (lo : a < 0x103000) :
    afterStores m a = ServicePlatformPeerEffect.finalRamAt false (byte v) a := by
  rw [ServicePlatformInvokePost.off _ a (by omega) (by omega), r.trace.keeps.first a (by omega),
    memory, ServicePlatformShimFrame.off _ a (by omega) (by omega),
    ServicePlatformRejoinPaid.post, ServicePlatformRejoinFetch.post]
  iterate 4 rw [walk a lo]

theorem kept (h : ServicePlatform.Handoff initial ram)
    (start : Started ram mode scratch gf retire p x k)
    (c : Called ram x scratch gf retire p o e w q d v out z)
    (r : Pending p x v z y m)
    (ret : ServicePlatformFirstEntry.Returned t x b scratch o)
    (same : ∀ a, ServicePlatform.reserved a → b a = ServicePlatformUserSeed.backing ram
      (ServicePlatformStepMarks.marks ts (byte x)) a)
    (a : Nat) (key : Key a) : afterStores m a = ServicePlatformIntDescriptor.overlay ram ram a := by
  unfold Key at key
  have lo : a < 0x103000 := by omega
  have outside : ServicePlatformStepMemory.Outside a := by
    intro u l hl
    cases u <;> simp only [root] <;> omega
  have away : ServicePlatformYieldPaid.OutsideAt true a := by
    change (a < 0x116f18 ∨ 0x116fc8 ≤ a) ∧ (a < 0x113000 ∨ 0x113008 ≤ a) ∧ _
    omega
  have back := c.resumed.selected
  have s := back.delivered.resumed.selected
  rw [low r a lo, ServicePlatformPeerEffect.frame_at false _ a outside (by omega) (by omega),
    back.live.untouched a away, back.delivered.outside a (by omega),
    ServicePlatformPeerPaid.post, walk a lo, walk a lo,
    ServicePlatformPeerEffect.frame _ a outside (by omega) (by omega),
    s.live.outside a (by unfold ServicePlatformYieldPaid.Outside; omega),
    s.delivered.outside a (by omega), ServicePlatformFirst.afterFetch, walk a lo, walk a lo,
    ret.bytes, ServicePlatformFirstEffect.frame _ _ a outside (by omega) (by omega),
    same a (by unfold ServicePlatform.reserved; omega), ServicePlatformUserSeed.below _ _ a lo (by omega)]
  exact ServicePlatformIntDescriptor.local_eq _ _ _ a
    (ServicePlatformIntFreeze.before h (start.connected h).1.returned.frame ts a lo (by omega))

theorem control (c : Called ram x scratch gf retire p o e w q d v out z)
    (r : Pending p x v z y m) :
    word (afterStores m) 0x101128 = 0x109000 ∧ word (afterStores m) 0x1010c4 = 0x10d000 := by
  have keep (a : Nat) (ha : a+8 ≤ 0x103000) : word (afterStores m) a = word out.ram a := by
    rw [c.resumed.returned.bytes]
    exact ServicePlatformYieldState.agree fun j _ hi => low r j (by omega)
  rw [keep _ (by decide), keep 0x1010c4 (by decide)]
  exact ⟨c.resumed.returned.current,c.resumed.returned.tss⟩

#print axioms kept
#print axioms control
end FormLang.Architecture.ServicePlatformExitBytes
