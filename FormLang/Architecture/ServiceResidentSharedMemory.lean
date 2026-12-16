import FormLang.Architecture.ServiceResidentSharedSlots
import FormLang.Architecture.ServiceResidentFrontErase

namespace FormLang.Architecture.ServiceResidentWitnessElf.Nonce.Shared
open ServiceResidentBus
open ServiceResidentWipe (partialWipe erase_exact prefix_bounds)

theorem effect (m : BootByteWalk.Bytes) (v : State) :
    (Done (install m v) ↔ Done v) ∧ reads (install m v) = reads v ∧
    cursor (install m v) = cursor v ∧ (install m v).latch = v.latch ∧
    (install m v).written = v.written ∧ (install m v).erased = v.erased := by
  cases v with
  | prior h => cases h <;> exact ⟨Iff.rfl, rfl, rfl, rfl, rfl, rfl⟩
  | intake | refusal => exact ⟨Iff.rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem source (m : BootByteWalk.Bytes) (v : State) :
    (install m v).source = blend v.source m := by
  cases v with
  | prior h => cases h <;> exact image m _
  | intake | refusal => exact image m _

theorem memory {x ie st d v} (a : Reached x ie st d v) (m : BootByteWalk.Bytes) :
    (install m v).memory = blend v.memory m := by
  rw [State.memory, source, (effect m v).2.2.2.2.2, ServiceResidentWipe.Scrub.ram,
    a.erasure.1, a.erasure.2.2]
  change partialWipe resident (blend v.source m) v.erased.length = _
  funext p
  by_cases h : Safe p
  · simp only [partialWipe, erase_exact, blend, ite_eq_left h]
  · rw [(prefix_bounds Return.wipeCode (blend v.source m) v.erased.length).2 p (mt safe_write h)]
    simp only [blend, ite_eq_right h]

#print axioms memory
#print axioms effect
end FormLang.Architecture.ServiceResidentWitnessElf.Nonce.Shared
