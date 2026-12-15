import FormLang.Architecture.ServicePlatformSettleDispatch
import FormLang.Architecture.ServicePlatformSettleReadback
import FormLang.Architecture.ServicePlatformFinalLedger

namespace FormLang.Architecture.ServicePlatformSettleRows
open ServicePlatformSettleDispatch (Sent)
open ServicePlatformIntQuota (view)
open ServicePlatformInitBytes (byte)
open ServicePlatformExitReset (output)
open ServiceLoaderTrace (QuotaKey)
open Sys.KBootQuota (Held Same addr)

theorem paid {lsr m x t j i y v z r f g} (s : Sent lsr m x t j i y v z r f g) :
    Held (view (byte (output z))) i 1 true ∧ BootQuotaChain.NoReplay (view (byte (output z))) i := by
  obtain ⟨live, noReplay, _⟩ := ServicePlatformSettleReadback.paid s.settled s.frame
  exact ⟨live, noReplay⟩

/-- B's handler preserves A's reservation and account in the readable byte image. -/
theorem carry {lsr m x t j y v z r f g zr a} (s : Sent lsr m x t j true y v z r f g)
    (safe : ServicePlatformFinalSafe.Safe zr a m) :
    Same false (view (byte (output zr))) (view (byte (output z))) := by
  have reset := s.settled.trace.reset
  have delivered := (ServicePlatformFinalLedger.paid safe reset.mem reset.ready).2.2
  have peer := (ServicePlatformSettleReadback.paid s.settled s.frame).2.2
  have kept (q : Nat) (key : QuotaKey (8*q)) :
      ServicePlatformInitReset.ledger (ServicePlatformInitABI.back y) q = view (byte (output zr)) q :=
    (ServicePlatformSettleLedger.kept reset q key).trans
      ((delivered q key).trans (safe.ledger _ key))
  refine ⟨peer.1.trans (kept _ (by unfold QuotaKey; decide)), ?_⟩
  intro k hk
  refine (peer.2 k hk).trans (kept (addr false + k) ?_)
  right; right; right
  simp only [show addr false = 0xc0040 from rfl]
  omega

theorem closed {lsr m x t j y v z r f g zr a} (s : Sent lsr m x t j true y v z r f g)
    (safe : ServicePlatformFinalSafe.Safe zr a m)
    (prior : Held (view (byte (output zr))) false 1 true) :
    ∀ i, Held (view (byte (output z))) i 1 true ∧ BootQuotaChain.NoReplay (view (byte (output z))) i := by
  intro i
  cases i with
  | false =>
    have live := prior.move (carry s safe)
    exact ⟨live, BootQuotaChain.noReplay live⟩
  | true => exact paid s

#print axioms paid
#print axioms carry
#print axioms closed
end FormLang.Architecture.ServicePlatformSettleRows
