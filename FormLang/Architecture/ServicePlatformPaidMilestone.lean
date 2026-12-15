import FormLang.Architecture.ServicePlatformSettleDispatch

/-! Exact stopping counts for a dispatch with quota call costs 140 and 61. -/
namespace FormLang.Architecture.ServicePlatformPaidMilestone
open ServicePlatformSettleDispatch (Sent work count dest)
open ServicePlatformFrontStep (start)

variable {lsr m x t j i y v z r} (s : Sent lsr m x t j i y v z r 140 61)
include s

theorem costs : ServicePlatformSettlePair.cost i 140 61 = (if i then 1259 else 1258) ∧
    5 + (work i + 1) + 3 = (if i then 30 else 31) ∧ count j 140 61 = 12627 + j := by
  rw [s.settled.price.1]
  unfold count work
  split <;> exact ⟨rfl, rfl, by omega⟩

theorem afterQuota (k : Nat) :
    (∃ u, ServicePlatformSettleRun.run lsr m k (start x) = some u ∧ u.pc = 0x100310) ↔
      k = (if i then 12597 else 12596) + j := by
  rw [s.settled.exact]
  have price := s.price
  rw [(costs s).2.1, (costs s).2.2] at price
  cases i <;> simp only [Bool.false_eq_true, ↓reduceIte] at price ⊢ <;> omega

theorem boundary (k : Nat) :
    (∃ u, ServicePlatformSettleDispatchRun.run lsr m k (start x) = some u ∧ u.pc = dest i) ↔
      k = 12627 + j := by
  rw [s.exact, (costs s).2.2]

#print axioms costs
#print axioms afterQuota
#print axioms boundary
end FormLang.Architecture.ServicePlatformPaidMilestone
