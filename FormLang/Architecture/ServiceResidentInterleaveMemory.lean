import FormLang.Architecture.ServiceResidentInterleavePhase

namespace FormLang.Architecture.ServiceResidentWitnessElf.Done.Bus
open Backend.X64
open ServicePilotWirePoll (Status)
open ServiceResidentWipe ServiceResidentBus
open BootByteWalk (Bytes)
open Nonce.Shared (backing fill blend)
open Enroll (S Core machine point)
open Enroll.Fabric (overlay)

variable {ram cpu plan x ie st d f v}

theorem Reached.erasure (a : Reached x ie st d f v) (boot : Startup.Run ram cpu plan x) :
    (erased v).reverse = (writes resident).take (erased v).length ∧
    (erased v).length ≤ 10243 ∧ memory v = partialWipe resident (source v) (erased v).length := by
  cases a with
  | before path => exact (Enroll.Fabric.reached boot path).erasure
  | active => exact ⟨rfl, Nat.zero_le _, rfl⟩
  | scrub _ w =>
    obtain ⟨_, _, pre⟩ := w.prefix_at
    refine ⟨pre.stores, ?_, pre.mem⟩
    have count := congrArg List.length pre.stores
    rw [List.length_reverse, List.length_take, (lengths Return.wipeCode).1] at count
    exact Nat.le_trans (Nat.le_of_eq count) (Nat.min_le_right _ _)

theorem Reached.fixed (a : Reached x ie st d f v)
    (boot : Startup.Run ram cpu plan x) : ∀ p, ¬Written p → memory v p = Prime.image x.m.mem p := by
  intro p away
  have mem := (a.erasure boot).2.2
  cases a with
  | before path => exact (Enroll.Fabric.reached boot path).fixed boot p away
  | active _ _ _ h | scrub h _ =>
    rw [mem, (prefix_bounds Return.wipeCode _ _).2 p away]
    exact h p away

theorem memory_install (boot : Startup.Run ram cpu plan x) (a : Reached x ie st d f v) (m : Bytes) :
    memory (install m v) = blend (memory v) m := by
  have r := a.erasure boot
  cases a with
  | before path => exact Enroll.Fabric.memory_install (Enroll.Fabric.reached boot path) m
  | active => exact Nonce.Shared.image m _
  | @scrub s u h w =>
    change Scrub.ram (Prime.image (fill m s.base.m.mem)) (erased (.scrub s u)) = _
    rw [Nonce.Shared.image, Scrub.ram, r.1, r.2.2]
    change partialWipe resident (blend (Prime.image s.base.m.mem) m) u.stores.length = _
    funext p
    by_cases hp : Safe p
    · simp only [partialWipe, erase_exact, blend, ite_eq_left hp, source, erased, backingState, Enroll.Fabric.source, Enroll.Fabric.erased]
    · rw [(prefix_bounds Return.wipeCode _ _).2 p (mt safe_write hp)]
      simp only [blend, ite_eq_right hp]

#print axioms Reached.erasure
#print axioms Reached.fixed
#print axioms memory_install
end FormLang.Architecture.ServiceResidentWitnessElf.Done.Bus
