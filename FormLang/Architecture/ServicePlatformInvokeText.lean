import FormLang.Architecture.ServicePlatformShimDma

namespace FormLang.Architecture.ServicePlatformInvokeText
open Backend.X64 Backend.X64ShippedAccept BootByteWalk Sys.KBootPages
open ServicePlatformInitBytes (byte)
open ServicePlatformShim (Called memory)
open ServicePlatformRun (Started)

variable {initial ram b : Bytes} {x w v z : XSt} {mode : ServiceModeSwitch.Input}
  {B k : Nat} {lsr gf : Nat → Nat} {retire : BootInterrupt.Hook}
  {scratch : Sys.X86Trap.St} {p : ServiceRun.Pair staged B lsr}
  {o q out : ServicePlatformFirstResume.Output} {e d : ServicePlatformIntRun.Event}
  {ts : List Tenant} {t : Tenant}

def Text (m : Bytes) : Prop := ∀ a, 0x200000 ≤ a → a < 0x2001c2 →
  m a = staged[0x19000+(a-0x200000)]?.getD 0

private theorem kept (h : ServicePlatform.Handoff initial ram)
    (start : Started ram mode scratch gf retire p x k)
    (ret : ServicePlatformFirstEntry.Returned t x b scratch o)
    (same : ∀ a, ServicePlatform.reserved a → b a = ServicePlatformUserSeed.backing ram
      (ServicePlatformStepMarks.marks ts (byte x)) a)
    (c : Called ram x scratch gf retire p o e w q d v out z) : Text (memory v) := by
  intro a lo hi
  have r := c.resumed
  have s := r.selected.delivered.resumed.selected
  have away : ServicePlatformYieldPaid.OutsideAt true a := by
    change (a < 0x116f18 ∨ 0x116fc8 ≤ a) ∧ (a < 0x113000 ∨ 0x113008 ≤ a) ∧ _
    omega
  unfold memory
  rw [ServicePlatformShimFrame.off _ a (by omega) (by omega),
    ServicePlatformRejoinPaid.frame _ a (by omega), r.selected.live.untouched a away,
    r.selected.delivered.outside a (by omega), ServicePlatformPeerPaid.frame _ a (by omega),
    s.live.outside a (by unfold ServicePlatformYieldPaid.Outside; omega)]
  refine (ServicePlatformYieldBytes.user h (start.connected h).1.returned.frame ret same
    s.delivered a lo hi).trans ?_
  have eq := congrFun (ServicePlatform.reload h) a
  rw [ServiceLoader.byte staged_receipt, ite_eq_left ⟨lo,hi⟩] at eq
  exact eq.symm

theorem quiet (h : ServicePlatform.Handoff initial ram)
    (start : Started ram mode scratch gf retire p x k)
    (entry : ServicePlatformFirst.Entry ram x scratch gf retire p ts t o)
    (c : Called ram x scratch gf retire p o e w q d v out z) : Text (memory v) :=
  kept h start entry.2.1 (ts := ts) (fun _ _ => rfl) c

theorem device {s last} (h : ServicePlatform.Handoff initial ram)
    (start : Started ram mode scratch gf retire p x k)
    (entry : ServicePlatformDma.Entry ram x scratch gf retire p s last t o)
    (c : Called ram x scratch gf retire p o e w q d v out z) : Text (memory v) :=
  kept h start entry.restore (ts := ServicePlatformDma.roots s) (ServicePlatformDma.inside _ _) c

#print axioms kept
#print axioms quiet
#print axioms device
end FormLang.Architecture.ServicePlatformInvokeText
