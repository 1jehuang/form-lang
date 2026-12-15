import FormLang.Architecture.ServicePlatformExitSafe

namespace FormLang.Architecture.ServicePlatformExitLedger
open Backend.X64 BootByteWalk
open ServicePlatformInitReset (ledger)
open ServiceLoaderTrace (QuotaKey)

private theorem reservation {r : Nat → Nat} {y : XSt}
    (eq : ∀ j, QuotaKey (8*j) → ledger y j = r j) (i : Bool) :
    Sys.KBootQuota.Same i r (ledger y) := by
  constructor
  · exact eq _ (by cases i <;> unfold QuotaKey <;> decide)
  · intro k hk
    apply eq
    right; right; right
    cases i <;> simp only [show Sys.KBootQuota.addr false = 0xc0040 from rfl,
      show Sys.KBootQuota.addr true = 0xc0047 from rfl] <;> omega

/-- Reset entry keeps both live reservations and the original account widths. -/
theorem paid {x v y irq : XSt} {m : Bytes} (a : ServicePlatformExitSafe.Safe x v m)
    (fit : Quota.Low.Fits (ledger x)) (mem : irq.m.mem = BootByteWalk.word m)
    (h : BootExitToReset.Ready false irq y) :
    Quota.Low.Fits (ledger y) ∧ (∀ i, Sys.KBootQuota.Held (ledger y) i 1 false) ∧
      ∀ i, Sys.KBootQuota.Same i (ledger x) (ledger y) := by
  have kept (j) (key : QuotaKey (8*j)) : ledger y j = ServicePlatformIntQuota.view m j := by
    refine (h.rest _ ?_).trans (congrFun mem _)
    have lo : 0x101008 < BootSerialAccess.word false 2 := by decide
    have hi : BootInterrupt.frame false + 120 ≤ 0x4001e0 := by decide
    unfold QuotaKey at key
    unfold BootExitToReset.Outside
    omega
  have original (j) (key : QuotaKey (8*j)) : ledger y j = ledger x j :=
    (kept j key).trans (a.quota _ key (by omega))
  refine ⟨?_, fun i => (a.held i).move (reservation kept i), reservation original⟩
  intro j hj
  rw [original j]
  · exact fit j hj
  · rcases hj with rfl | bounds
    · exact .inr (.inr (.inl rfl))
    · exact .inr (.inr (.inr (by omega)))

#print axioms paid
end FormLang.Architecture.ServicePlatformExitLedger
