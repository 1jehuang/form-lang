import FormLang.Architecture.ServiceResidentRelayStage

namespace FormLang.Architecture.ServiceResidentWitnessElf.Relay
open Backend.X64
open ServicePilotWirePoll (Status)
open ServiceResidentWipe ServiceResidentBus
open Enroll (S machine)
open Done (State)
open Done.Bus (install memory merge)
open Enroll.Fabric (overlay)
open Nonce.Shared (blend)

/-- Exterior frame and ordered wipe prefix in the fixed 64-bit resident projection. -/
theorem At.view {ram c plan x ie st d f v} (a : At x ie st d f v)
    (boot : Startup.Run ram c plan x) :
    (∀ i, ¬Written i → memory v i = Prime.image x.m.mem i) ∧
    (∀ m, memory (install m v) = blend (memory v) m) ∧
    (Done.Bus.erased v).reverse = (writes resident).take (Done.Bus.erased v).length ∧
    (Done.Bus.erased v).length ≤ 10243 ∧
    memory v = partialWipe resident (Done.Bus.source v) (Done.Bus.erased v).length := by
  cases a with
  | front path _ =>
    have h := Done.Bus.reached boot path
    exact ⟨h.fixed boot, Done.Bus.memory_install boot h, h.erasure boot⟩
  | row _ _ fixed | back _ _ fixed _ =>
    exact ⟨fixed, fun m => Submit.image m _, rfl, Nat.zero_le _, rfl⟩
  | wipe h => exact ⟨h.fixed boot, Done.Bus.memory_install boot h, h.erasure boot⟩

/-- Installing arbitrary bytes preserves the prefix and updates its source. -/
theorem At.actual {ram c plan x ie st d f v} (a : At x ie st d f v)
    (boot : Startup.Run ram c plan x) (m : BootByteWalk.Bytes) :
    let w := install m v
    (Done.Bus.erased w).reverse = (writes resident).take (Done.Bus.erased w).length ∧
    (Done.Bus.erased w).length ≤ 10243 ∧
    memory w = partialWipe resident (Done.Bus.source w) (Done.Bus.erased w).length := by
  dsimp only
  rw [(Done.Bus.effect m v).2.2.2.2]
  obtain ⟨_, image, pref, bound, mem⟩ := a.view boot
  refine ⟨pref, bound, ?_⟩
  rw [image, Done.Bus.source_install, mem]
  funext i
  by_cases h : Safe i
  · simp only [partialWipe, erase_exact, blend, ite_eq_left h]
  · rw [(prefix_bounds Return.wipeCode _ _).2 i (mt safe_write h)]
    simp only [blend, ite_eq_right h]

#print axioms At.view
#print axioms At.actual
end FormLang.Architecture.ServiceResidentWitnessElf.Relay
