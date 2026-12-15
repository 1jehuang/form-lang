import FormLang.Architecture.ServicePlatformFinalSafe

namespace FormLang.Architecture.ServicePlatformFinalLedger
open Backend.X64 BootByteWalk
open ServicePlatformInitReset (ledger)
open ServiceLoaderTrace (QuotaKey)
private theorem readBound (ram : Bytes) (a n : Nat) : readLE ram a n < 256^n := by
  induction n generalizing a with
  | zero => simp [readLE]
  | succ n ih =>
    rw [readLE, Nat.pow_succ]
    have := ih (a+1)
    have := (ram a).toNat_lt
    omega

/-- Delivered bytes bound every account and preserve B's charge across reset entry. -/
theorem paid {zr : XSt} {a : ServicePlatformIntRun.Event} {m : Bytes} {irq y : XSt}
    (s : ServicePlatformFinalSafe.Safe zr a m) (mem : irq.m.mem = BootByteWalk.word m)
    (h : BootExitToReset.Ready true irq y) :
    Quota.Low.Fits (ledger y) ∧ Sys.KBootQuota.Held (ledger y) true 1 false ∧
      ∀ j, QuotaKey (8*j) → ledger y j = ServicePlatformIntQuota.view m j := by
  have kept (j) (key : QuotaKey (8*j)) : ledger y j = ServicePlatformIntQuota.view m j := by
    refine (h.rest _ ?_).trans (congrFun mem _)
    have lo : 0x101008 < BootSerialAccess.word true 2 := by decide
    have hi : BootInterrupt.frame true + 120 ≤ 0x4001e0 := by decide
    unfold QuotaKey at key
    unfold BootExitToReset.Outside
    omega
  refine ⟨?_, s.held.move ⟨?_, ?_⟩, kept⟩
  · intro j hj
    rw [kept j]
    · exact readBound m (8*j) 8
    · rcases hj with rfl | bounds
      · exact .inr (.inr (.inl rfl))
      · exact .inr (.inr (.inr (by omega)))
  · exact kept _ (by unfold QuotaKey; decide)
  · intro k hk
    apply kept
    right; right; right
    simp only [show Sys.KBootQuota.addr true = 0xc0047 from rfl]; omega

#print axioms paid
end FormLang.Architecture.ServicePlatformFinalLedger
