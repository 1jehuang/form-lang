import FormLang.Architecture.ServicePlatformRejoinDma
import FormLang.Architecture.ServicePlatformShimWarm

/-! No payload overlay on A's reentry. Both entire private request pages
are read from the bytes left by the two gate and dispatcher executions. -/
namespace FormLang.Architecture.ServicePlatformShimPages
open Backend.X64 Backend.X64ShippedAccept BootByteWalk Sys.KBootPages
open ServicePlatformInitBytes (byte)
open ServicePlatformRejoinPaid renaming post → afterFetch
open ServicePlatformRejoin (Resumed)
open ServicePlatformRun (Started)

variable {initial ram b m : Bytes} {x w v : XSt} {mode : ServiceModeSwitch.Input}
  {B k : Nat} {lsr gf : Nat → Nat} {retire : BootInterrupt.Hook}
  {scratch : Sys.X86Trap.St} {p : ServiceRun.Pair staged B lsr}
  {o q out : ServicePlatformFirstResume.Output} {e d : ServicePlatformIntRun.Event}
  {ts : List Tenant} {t : Tenant}

def Pages (m : Bytes) : Prop := ∀ (u : Tenant) (j : Nat), j < 512 →
  word m (Placement.dataPA u + 8*j) = entry staged (root u + 4) j

theorem Pages.keep {n : Bytes} (l : Pages m)
    (same : ∀ u a, Placement.dataPA u ≤ a → a < Placement.dataPA u + 4096 → n a = m a) :
    Pages n := by
  intro u j hj
  refine Eq.trans (ServicePlatformYieldState.agree ?_) (l u j hj)
  intro a lo hi
  exact same u a (by omega) (by omega)

theorem loaded (h : ServicePlatform.Handoff initial ram) : Pages ram := by
  intro u j hj
  exact ServicePlatformRun.physical h (root u + 4) j (by cases u <;> decide)
    (by cases u <;> decide) hj

theorem kept (h : ServicePlatform.Handoff initial ram)
    (start : Started ram mode scratch gf retire p x k)
    (ret : ServicePlatformFirstEntry.Returned t x b scratch o)
    (same : ∀ a, ServicePlatform.reserved a → b a = ServicePlatformUserSeed.backing ram
      (ServicePlatformStepMarks.marks ts (byte x)) a)
    (r : Resumed ram x scratch gf retire p o e w q d v out)
    (a : Nat) (key : (0x107000 ≤ a ∧ a < 0x108000) ∨ (0x111000 ≤ a ∧ a < 0x112000)) :
    afterFetch (byte v) a = ram a := by
  have s := r.selected.delivered.resumed.selected
  have away : ServicePlatformYieldPaid.OutsideAt true a := by
    change (a < 0x116f18 ∨ 0x116fc8 ≤ a) ∧ (a < 0x113000 ∨ 0x113008 ≤ a) ∧ _
    omega
  rw [ServicePlatformRejoinPaid.frame _ a (by omega), r.selected.live.untouched a away,
    r.selected.delivered.outside a (by omega), ServicePlatformPeerPaid.frame _ a (by omega),
    s.live.outside a (by unfold ServicePlatformYieldPaid.Outside; omega)]
  exact ServicePlatformYieldBytes.data h (start.connected h).1.returned.frame ret same s.delivered a key

theorem pages (h : ServicePlatform.Handoff initial ram)
    (start : Started ram mode scratch gf retire p x k)
    (ret : ServicePlatformFirstEntry.Returned t x b scratch o)
    (same : ∀ a, ServicePlatform.reserved a → b a = ServicePlatformUserSeed.backing ram
      (ServicePlatformStepMarks.marks ts (byte x)) a)
    (r : Resumed ram x scratch gf retire p o e w q d v out) : Pages (afterFetch (byte v)) := by
  apply (loaded h).keep
  intro u a lo hi
  apply kept h start ret same r
  cases u <;> simp only [Placement.dataPA,root] at lo hi <;> omega

theorem quiet (h : ServicePlatform.Handoff initial ram)
    (start : Started ram mode scratch gf retire p x k)
    (f : ServicePlatformFirst.Entry ram x scratch gf retire p ts t o)
    (r : Resumed ram x scratch gf retire p o e w q d v out) : Pages (afterFetch (byte v)) :=
  pages h start f.2.1 (ts := ts) (fun _ _ => rfl) r

theorem device {s last} (h : ServicePlatform.Handoff initial ram)
    (start : Started ram mode scratch gf retire p x k)
    (f : ServicePlatformDma.Entry ram x scratch gf retire p s last t o)
    (r : Resumed ram x scratch gf retire p o e w q d v out) : Pages (afterFetch (byte v)) :=
  pages h start f.restore (ts := ServicePlatformDma.roots s) (ServicePlatformDma.inside _ _) r

#print axioms kept
#print axioms quiet
#print axioms device
end FormLang.Architecture.ServicePlatformShimPages
