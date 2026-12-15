import FormLang.Architecture.ServicePlatformFinalBudget

/-! Modeled instruction subtotal through final OUT, excluding HLT. Not continuous execution. -/
namespace FormLang.Architecture.ServicePlatformDonePrice
open Backend.X64 Backend.X64ShippedAccept BootByteWalk Hardware
open ServicePlatformFinal (Complete total)
open ServicePlatformFinalRun (End)
open ServicePlatformDma (Schedule Batch)

variable {ram : Bytes} {x : XSt} {B k j : Nat} {lsr gf : Nat → Nat}
  {scratch : Sys.X86Trap.St} {retire : BootInterrupt.Hook}
  {p : ServiceRun.Pair staged B lsr} {s : Schedule} {last : Batch}
  {t : Sys.KBootPages.Tenant} {r : End}

theorem price {mode : ServiceModeSwitch.Input}
    (h : Complete ram x scratch gf retire p k j s last t r)
    (start0 : ServicePlatformRun.Started ram mode scratch gf retire p x k)
    {n : Nat} (cost : n + 3 * (r.first.reads + r.second.reads) = 173 + 3 * j) :
    total k p.a.m p.d.m + n = k + 24460 + 3 * j ∧
    total k p.a.m p.d.m + n ≤ 25289 + 357 * B := by
  rw [ServicePlatformFinalBudget.price h, ServicePlatformFinalBudget.base]
  have boot := (start0.launch ram gf).bound
  have reads := h.checked.reads
  omega

theorem ready {p : ServiceRun.Pair staged 1 lsr} {mode : ServiceModeSwitch.Input}
    (h : Complete ram x scratch gf retire p k j s last t r)
    (start0 : ServicePlatformRun.Started ram mode scratch gf retire p x k)
    {n : Nat} (cost : n + 3 * (r.first.reads + r.second.reads) = 173 + 3 * j) :
    total k p.a.m p.d.m + n = k + 24817 := by
  rw [(price h start0 cost).1]
  have reads := h.checked.reads
  omega

#print axioms price
#print axioms ready
end FormLang.Architecture.ServicePlatformDonePrice
