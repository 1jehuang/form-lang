import FormLang.Architecture.ServicePlatformSettleDecision

namespace FormLang.Architecture.ServicePlatformSettleDecisionCuts
open Backend.X64 Backend.X64ShippedAccept ServicePlatformSettleABI
open ServicePlatformInitBytes (byte)

/-- Every decoded prefix of either decision preserves the code page and
    confines low-memory writes to the scratch space below the return PC. -/
theorem safe {i op pc x y m n bit k}
    (h : ServicePlatformSettleDecision.Returned i op pc x y m n bit k)
    (s : State i x m) {body p t j} (d : Quota.Low.Decoded staged i op body)
    (pre : XSteps (Quota.Low.text body) 0 (issue i x pc) p t j) :
    j ≤ 164 ∧ Dispatch.Low.Stable (issue i x pc) t ∧
    (∀ a, a < 0x400000 → (a < slot i - 48 ∨ slot i ≤ a) →
      t.m.mem a = (issue i x pc).m.mem a) ∧
    (∀ a, 0x117000 ≤ a → a < 0x118000 → byte t a = byte (issue i x pc) a) ∧
    ∀ ins, fetchX (Quota.Low.text body) p = some ins →
      Quota.Access.Confined (issue i x pc) t i ins := by
  have sp := (ServicePlatformSettleEnter.pushed s pc).1
  obtain ⟨bound, stable, confined⟩ := Quota.Access.prefix_safe d h.entry pre
  exact ⟨bound, stable, ServicePlatformSettlePrefix.off d h.entry sp pre,
    ServicePlatformSettlePrefix.kept d h.entry sp pre, confined⟩

#print axioms safe
end FormLang.Architecture.ServicePlatformSettleDecisionCuts
