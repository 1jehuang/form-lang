import FormLang.Architecture.ServicePlatformContinueKeep
import FormLang.Architecture.ServicePlatformInvokeExit

namespace FormLang.Architecture.ServicePlatformResultMark
open Backend.X64 Backend.X64ShippedAccept BootByteWalk
open ServiceSupervisor (postRam)
open ServicePlatformInvokePost (off_at postAt)

private def accessed (b : UInt8) := UInt8.ofNat (X86.setA b.toNat)

/-- The user walks share the two upper entries but skip the low huge page. -/
private theorem low (v : XSt) :
    accessed (ServicePlatformContinueKeep.memory v 0x10f000) = ServicePlatformContinueKeep.memory v 0x10f000 := by
  let n := ServicePlatformPeerEffect.finalRamAt true (ServicePlatformInitBytes.byte (ServicePlatformExitReset.output v))
  have fixed : postRam n .b = n := ServicePlatformStepMarks.repeated .b _ 1
  have call (b : Bytes) : ServicePlatformShimLive.postAt .b b 0x10f000 = b 0x10f000 := by rfl
  have fetch (b : Bytes) : ServicePlatformRejoinFetch.post b .b 0x10f000 = b 0x10f000 := by rfl
  unfold ServicePlatformContinueKeep.memory ServicePlatformContinuePaid.post
  rw [call,fetch]
  have leaf (b : Bytes) (h : postRam b .b = b) : accessed (b 0x10f000) = b 0x10f000 :=
    congrFun h 0x10f000
  exact leaf n fixed

theorem marked {zr : XSt} {m : Bytes}
    (keep : ServicePlatformInvokeStep.Keeps (ServicePlatformContinueKeep.memory zr) m .b)
    (marks : ServicePlatformInvokeMarks.Marked m .b) :
    postRam (postAt .b m) .b = postAt .b m := by
  funext a
  by_cases h : a = 0x10d000
  · subst a
    change accessed (postAt .b m 0x10d000) = postAt .b m 0x10d000
    rw [off_at .b _ _ (by decide) (by decide)]
    exact congrFun marks.text 0x10d000
  by_cases k : a = 0x10e000
  · subst a
    change accessed (postAt .b m 0x10e000) = postAt .b m 0x10e000
    rw [off_at .b _ _ (by decide) (by decide)]
    exact congrFun marks.text 0x10e000
  by_cases l : a = 0x10f000
  · subst a
    change accessed (postAt .b m 0x10f000) = postAt .b m 0x10f000
    rw [off_at .b _ _ (by decide) (by decide), keep _ (by decide)]
    exact low zr
  change access (access (access (postAt .b m) 0x10d000) 0x10e000) 0x10f000 a = _
  simp only [access, mark, ite_eq_right l, ite_eq_right k, ite_eq_right h]

#print axioms marked
end FormLang.Architecture.ServicePlatformResultMark
