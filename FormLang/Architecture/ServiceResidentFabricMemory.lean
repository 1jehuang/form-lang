import FormLang.Architecture.ServiceResidentFabricPhase
import FormLang.Architecture.ServiceResidentSharedMemory

namespace FormLang.Architecture.ServiceResidentWitnessElf.Enroll.Fabric
open Backend.X64
open ServicePilotWirePoll (Status)
open ServiceResidentWipe ServiceResidentBus
open BootByteWalk (Bytes)
open Nonce.Shared (backing fill blend)

theorem Reached.erasure {x ie st d v} (a : Reached x ie st d v) :
    (erased v).reverse = (writes resident).take (erased v).length ∧
    (erased v).length ≤ 10243 ∧ memory v = partialWipe resident (source v) (erased v).length := by
  cases a with
  | prior _ r => exact r.erasure
  | header => exact ⟨rfl, Nat.zero_le _, rfl⟩
  | refusal _ w =>
    obtain ⟨_, _, pre⟩ := w.prefix_at
    refine ⟨pre.stores, ?_, pre.mem⟩
    have count := congrArg List.length pre.stores
    rw [List.length_reverse, List.length_take, (lengths Return.wipeCode).1] at count
    exact Nat.le_trans (Nat.le_of_eq count) (Nat.min_le_right _ _)

theorem Reached.fixed {ram cpu plan x ie st d v} (a : Reached x ie st d v)
    (boot : Startup.Run ram cpu plan x) : ∀ p, ¬Written p → memory v p = Prime.image x.m.mem p := by
  intro p away
  have mem := a.erasure.2.2
  cases a with
  | prior _ r => exact r.fixed (r.keeps boot) p away
  | header _ h _ | refusal h _ =>
    rw [mem, (prefix_bounds Return.wipeCode _ _).2 p away]
    exact h p away

theorem memory_install {x ie st d v} (a : Reached x ie st d v) (m : Bytes) :
    memory (install m v) = blend (memory v) m := by
  have r := a.erasure
  cases a with
  | prior _ t => exact Nonce.Shared.memory t m
  | header => exact Nonce.Shared.image m _
  | @refusal s u h w =>
    change Scrub.ram (Prime.image (fill m s.base.m.mem)) (erased (.refusal s u)) = _
    rw [Nonce.Shared.image, Scrub.ram, r.1, r.2.2]
    change partialWipe resident (blend (Prime.image s.base.m.mem) m) u.stores.length = _
    funext p
    by_cases hp : Safe p
    · simp only [partialWipe, erase_exact, blend, ite_eq_left hp, source, erased]
    · rw [(prefix_bounds Return.wipeCode _ _).2 p (mt safe_write hp)]
      simp only [blend, ite_eq_right hp]

#print axioms Reached.erasure
#print axioms Reached.fixed
#print axioms memory_install
end FormLang.Architecture.ServiceResidentWitnessElf.Enroll.Fabric
