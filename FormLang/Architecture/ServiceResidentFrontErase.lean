import FormLang.Architecture.ServiceResidentFrontView

namespace FormLang.Architecture.ServiceResidentWitnessElf.Nonce
open ServiceResidentWipe
open ServicePilotLiveDecode (bytes)

private theorem Wiping.erasure {w ie u} (a : Wiping w ie u) :
    u.stores.reverse = (writes resident).take u.stores.length ∧ u.stores.length ≤ 10243 ∧
    Scrub.ram (bytes w) u.stores = partialWipe resident (bytes w) u.stores.length := by
  obtain ⟨_, _, pre⟩ := a.prefix_at
  refine ⟨pre.stores, ?_, pre.mem⟩
  have count := congrArg List.length pre.stores
  rw [List.length_reverse, List.length_take, (lengths Return.wipeCode).1] at count
  exact Nat.le_trans (Nat.le_of_eq count) (Nat.min_le_right _ _)

theorem Reached.erasure {x ie st d v} (h : Reached x ie st d v) :
    v.erased.reverse = (writes resident).take v.erased.length ∧ v.erased.length ≤ 10243 ∧
    v.memory = partialWipe resident v.source v.erased.length := by
  cases h with
  | scrub _ a | refusal _ _ _ a => exact a.erasure
  | setup _ | serial _ _ | intake _ _ => exact ⟨rfl, Nat.zero_le _, rfl⟩

private theorem Wiping.scrubbed {w ie u} (a : Wiping w ie u) (sent : u.out ≠ none) :
    Cleared (Scrub.ram (bytes w) u.stores) := by
  obtain ⟨j, run⟩ := a.part
  have exec := a.map.steps ie
  rw [((exec.exact j u sent).mp run).2]
  exact exec.cleared.2

theorem Reached.scrubbed {x ie st d v} (h : Reached x ie st d v) (finish : Done v)
    (refused : ∀ p s, v ≠ .intake p s) (active : ∀ p u, v ≠ .prior (.serial p u)) :
    Cleared v.memory := by
  cases h with
  | setup _ => exact False.elim finish
  | serial _ _ => exact False.elim (active _ _ rfl)
  | intake _ _ => exact False.elim (refused _ _ rfl)
  | scrub _ a | refusal _ _ _ a => exact a.scrubbed finish

#print axioms Reached.erasure
#print axioms Reached.scrubbed
end FormLang.Architecture.ServiceResidentWitnessElf.Nonce
