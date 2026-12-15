import FormLang.Architecture.ServicePlatformExitBytes

namespace FormLang.Architecture.ServicePlatformExitRecord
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

theorem record (h : ServicePlatform.Handoff initial ram)
    (start : Started ram mode scratch gf retire p x k)
    (c : Called ram x scratch gf retire p o e w q d v out z)
    (r : Pending p x v z y m)
    (ret : ServicePlatformFirstEntry.Returned t x b scratch o)
    (same : ∀ a, ServicePlatform.reserved a → b a = ServicePlatformUserSeed.backing ram
      (ServicePlatformStepMarks.marks ts (byte x)) a)
    : word (afterStores m) 0x109008 = 0x103000 ∧ word (afterStores m) 0x109010 = 0x113000 ∧
      (word (afterStores m) 0x109018, BitVec.ofNat 64 (word (afterStores m) 0x109020)) =
        Receipt.job staged (BootTraceSample.offset false) := by
  have keep (a : Nat) (lo : 0x109008 ≤ a) (hi : a < 0x109028) : afterStores m a = ram a := by
    have walk (n : Bytes) (u : Tenant) : ServicePlatformUserTextWalk.post n u a = n a := by
      apply ServicePlatformPeerFetch.off
      cases u <;> simp only [root] <;> omega
    have outside : ServicePlatformStepMemory.Outside a := by
      intro u l hl
      cases u <;> simp only [root] <;> omega
    have away : ServicePlatformYieldPaid.OutsideAt true a := by
      change (a < 0x116f18 ∨ 0x116fc8 ≤ a) ∧ (a < 0x113000 ∨ 0x113008 ≤ a) ∧ _
      omega
    have back := c.resumed.selected
    have s := back.delivered.resumed.selected
    rw [ServicePlatformInvokePost.off _ a (by omega) (by omega), r.trace.keeps.first a (by omega),
      memory, ServicePlatformShimFrame.off _ a (by omega) (by omega),
      ServicePlatformRejoinPaid.post, ServicePlatformRejoinFetch.post]
    iterate 4 rw [walk]
    rw [ServicePlatformPeerEffect.frame_at false _ a outside (by omega) (by omega),
      back.live.untouched a away, back.delivered.outside a (by omega),
      ServicePlatformPeerPaid.post, walk, walk,
      ServicePlatformPeerEffect.frame _ a outside (by omega) (by omega),
      s.live.outside a (by unfold ServicePlatformYieldPaid.Outside; omega)]
    exact ServicePlatformYieldBytes.bounded h (start.connected h).1.returned.frame ret same
      s.delivered a (by omega)
  have read (a : Nat) (lo : 0x109008 ≤ a) (hi : a+8 ≤ 0x109028) :
      word (afterStores m) a = Sys.KBootPages.le staged (8192 + (a - 0x101000)) 8 := by
    have eq := ServiceLoader.cold staged_receipt ram a (by omega) (by omega)
    rw [ServicePlatform.reload h] at eq
    exact (ServicePlatformYieldState.agree (fun j _ _ => keep j (by omega) (by omega))).trans eq
  refine ⟨?_, ?_, Eq.trans ?_ (Receipt.jobs staged_receipt).1.symm⟩
  all_goals (repeat rw [read _ (by decide) (by decide), stagedView.le]) <;> decide +kernel

#print axioms record
end FormLang.Architecture.ServicePlatformExitRecord
