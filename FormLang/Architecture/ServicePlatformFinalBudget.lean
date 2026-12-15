import FormLang.Architecture.ServicePlatformFinal

/-! Poll-dependent instruction counts for the paired subtotal, not elapsed cycles. -/
namespace FormLang.Architecture.ServicePlatformFinalBudget
open Backend.X64 Backend.X64ShippedAccept BootByteWalk Hardware
open ServicePlatformFinal (Complete total)
open ServicePlatformFinalRun (End)
open ServicePlatformDma (Schedule Batch)

variable {ram : Bytes} {x : XSt} {B k j : Nat} {lsr gf : Nat → Nat}
  {scratch : Sys.X86Trap.St} {retire : BootInterrupt.Hook}
  {p : ServiceRun.Pair staged B lsr} {s : Schedule} {last : Batch}
  {t : Sys.KBootPages.Tenant} {r : End}

/-- Fixed subtotal before charging the three instructions per status read. -/
def base (k : Nat) := k + 24287

theorem price (h : Complete ram x scratch gf retire p k j s last t r) :
    total k p.a.m p.d.m = base k + 3 * (r.first.reads + r.second.reads) := by
  rw [h.prices.1, h.prices.2, total, ServicePlatformExitOutcome.subtotal, base]
  omega

private theorem rows (h : Complete ram x scratch gf retire p k j s last t r) :
    (52 ≤ r.first.reads ∧ r.first.reads ≤ 52 * B) ∧
    (52 ≤ r.second.reads ∧ r.second.reads ≤ 52 * B) := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,a,_,_,_,b,_⟩ := h.chain
  exact ⟨a.reads, b.reads⟩

theorem polls (h : Complete ram x scratch gf retire p k j s last t r) :
    104 ≤ r.first.reads + r.second.reads ∧ r.first.reads + r.second.reads ≤ 104 * B := by
  have := rows h
  omega

theorem budget (h : Complete ram x scratch gf retire p k j s last t r) :
    base k + 312 ≤ total k p.a.m p.d.m ∧ total k p.a.m p.d.m ≤ base k + 312 * B := by
  rw [price h]
  have := polls h
  omega

theorem ready {p : ServiceRun.Pair staged 1 lsr}
    (h : Complete ram x scratch gf retire p k j s last t r) :
    p.a.m = 871 ∧ p.d.m = 872 ∧ total k p.a.m p.d.m = base k + 312 := by
  rw [price h, h.prices.1, h.prices.2]
  have := rows h
  omega

#print axioms price
#print axioms polls
#print axioms budget
#print axioms ready
end FormLang.Architecture.ServicePlatformFinalBudget
