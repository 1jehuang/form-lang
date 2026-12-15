import FormLang.Architecture.ServicePlatformSettleInput
import FormLang.Architecture.ServicePlatformExitLedger

namespace FormLang.Architecture.ServicePlatformSettleLedger
open Backend.X64
open ServicePlatformInitReset (ledger)
open ServicePlatformInitABI (back)
open ServiceLoaderTrace (QuotaKey)

theorem kept {i m irq u y} (h : ServicePlatformExitCuts.Input i m irq u y) :
    ∀ j, QuotaKey (8*j) → ledger (back y) j = ledger u j := by
  intro j key
  unfold QuotaKey at key
  refine h.effect.frame (8*j) ?_ ?_
  · cases i <;> simp [Scrub.Low.outside, Scrub.Low.stack, ServiceHandoff.jobId,
      Sys.KBootQuota.job, Sys.KBootPages.root] <;> omega
  · intro k hk
    cases i <;> simp [Scrub.Low.first, ServiceHandoff.jobId, Sys.KBootQuota.job,
      Sys.KBootPages.root] <;> omega

theorem paid {i m irq u y} (h : ServicePlatformExitCuts.Input i m irq u y)
    (fits : Quota.Low.Fits (ledger u)) (live : Sys.KBootQuota.Held (ledger u) i 1 false) :
    Quota.Low.Fits (ledger (back y)) ∧ Sys.KBootQuota.Held (ledger (back y)) i 1 false := by
  refine ⟨?_, live.move ⟨kept h _ (by cases i <;> unfold QuotaKey <;> decide), ?_⟩⟩
  · intro j hj
    rw [kept h j]
    · exact fits j hj
    · rcases hj with rfl | bounds
      · exact .inr (.inr (.inl rfl))
      · exact .inr (.inr (.inr (by omega)))
  · intro k hk
    apply kept h
    right; right; right
    cases i <;> simp only [show Sys.KBootQuota.addr false = 0xc0040 from rfl,
      show Sys.KBootQuota.addr true = 0xc0047 from rfl] <;> omega

#print axioms kept
#print axioms paid
end FormLang.Architecture.ServicePlatformSettleLedger
