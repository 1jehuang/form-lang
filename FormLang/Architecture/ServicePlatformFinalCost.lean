import FormLang.Architecture.ServicePlatformResult

/-! Conditional instruction accounting for both projected paths, not elapsed time. -/
namespace FormLang.Architecture.ServicePlatformFinalCost
open Backend.X64 Backend.X64ShippedAccept BootByteWalk Hardware
open Sys.X86Trap (St)
open ServicePlatformExitOutcome (subtotal)

variable {B : Nat} {lsr : Nat → Nat}

/-- The six instructions outside the paired price are two reset RETs and four guest stores. -/
theorem price (p : ServiceRun.Pair staged B lsr) (k n m : Nat) (a : n = p.a.m) (b : m = p.d.m) :
    subtotal k n + 12 + 62 + 1 + 2 + m + 11284 + 21 = p.counted + 44 + (k+49) + 6 := by
  rw [subtotal, (ServicePlatformShimPair.cost p).1, a, b]
  omega

theorem bound {ram : Bytes} {mode : ServiceModeSwitch.Input} {scratch : St} {gf : Nat → Nat}
    {retire : BootInterrupt.Hook} {p : ServiceRun.Pair staged B lsr} {x : XSt} {k : Nat}
    (start : ServicePlatformRun.Started ram mode scratch gf retire p x k) (n m : Nat)
    (a : n ≤ BootSerialReturn.rowBound B) (b : m ≤ BootSerialReturn.rowBound B) :
    subtotal k n + 12 + 62 + 1 + 2 + m + 11284 + 21 ≤ 23685 + 2 * BootSerialReturn.rowBound B := by
  have pre := (start.launch ram gf).bound
  unfold subtotal
  omega

#print axioms price
#print axioms bound
end FormLang.Architecture.ServicePlatformFinalCost
