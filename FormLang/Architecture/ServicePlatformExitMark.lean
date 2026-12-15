import FormLang.Architecture.ServicePlatformInvoke

namespace FormLang.Architecture.ServicePlatformExitMark
open Backend.X64 Backend.X64ShippedAccept BootByteWalk
open ServiceSupervisor (postRam)
open ServicePlatformInvokePost (off)
open ServicePlatformInvokePost renaming post → afterStores

private def accessed (b : UInt8) := UInt8.ofNat (X86.setA b.toNat)

/-- The user walks share the two upper entries but skip the low huge page. -/
private theorem low (v : XSt) :
    accessed (ServicePlatformShim.memory v 0x105000) = ServicePlatformShim.memory v 0x105000 := by
  let n := ServicePlatformPeerEffect.finalRamAt false (ServicePlatformInitBytes.byte v)
  have fixed : postRam n .a = n := ServicePlatformStepMarks.repeated .a _ 1
  have call (b : Bytes) : ServicePlatformShimLive.post b 0x105000 = b 0x105000 := by rfl
  have fetch (b : Bytes) : ServicePlatformRejoinFetch.post b .a 0x105000 = b 0x105000 := by rfl
  unfold ServicePlatformShim.memory ServicePlatformRejoinPaid.post
  rw [call,fetch]
  have leaf (b : Bytes) (h : postRam b .a = b) : accessed (b 0x105000) = b 0x105000 :=
    congrFun h 0x105000
  exact leaf n fixed

variable {B : Nat} {lsr : Nat → Nat} {p : ServiceRun.Pair staged B lsr}
  {x v z y : XSt} {m : Bytes}

theorem marked (r : ServicePlatformInvoke.Pending p x v z y m) :
    postRam (afterStores m) .a = afterStores m := by
  funext a
  by_cases h : a = 0x103000
  · subst a
    change accessed (afterStores m 0x103000) = afterStores m 0x103000
    rw [off _ _ (by decide) (by decide)]
    exact congrFun r.trace.live.marks.text 0x103000
  by_cases k : a = 0x104000
  · subst a
    change accessed (afterStores m 0x104000) = afterStores m 0x104000
    rw [off _ _ (by decide) (by decide)]
    exact congrFun r.trace.live.marks.text 0x104000
  by_cases l : a = 0x105000
  · subst a
    change accessed (afterStores m 0x105000) = afterStores m 0x105000
    rw [off _ _ (by decide) (by decide), r.trace.keeps _ (by decide)]
    exact low v
  change access (access (access (afterStores m) 0x103000) 0x104000) 0x105000 a = _
  simp only [access, mark, ite_eq_right l, ite_eq_right k, ite_eq_right h]

#print axioms marked
end FormLang.Architecture.ServicePlatformExitMark
