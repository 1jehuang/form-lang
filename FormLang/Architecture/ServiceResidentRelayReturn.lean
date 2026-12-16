import FormLang.Architecture.ServiceResidentRelayDefs

namespace FormLang.Architecture.ServiceResidentWitnessElf.Relay
open Backend.X64
open ServicePilotWirePoll (Status)
open ServiceResidentWipe ServiceResidentBus
open Enroll (S machine)
open Done (State)
open Done.Bus (install memory merge)
open Enroll.Fabric (overlay)

private def Safe (x ie st d f k) (z : State) :=
  cpu x ie st d f k z = Done.runAt x ie st d f k z ∧
  ∀ y, Done.runAt x ie st d f k z = some (.active y) → ¬packet y.pc

private theorem scrub_safe (x ie st d f k s w) : Safe x ie st d f k (.scrub s w) := by
  induction k generalizing w with
  | zero => exact ⟨rfl, fun _ h => by cases h⟩
  | succ k ih =>
    unfold Safe
    rw [cpu, step, Done.runAt, Done.stepAt]
    case x_2 => intros; contradiction
    let m := ServicePilotLiveDecode.bytes (machine s)
    cases Scrub.step (Scrub.ram m) (Scrub.live m) w with
    | none => exact ⟨rfl, fun _ h => by cases h⟩
    | some u => exact ih u

private theorem post_safe {x ie st d f n s v k} (path : Mask.Trail st d n s v)
    (pc : v.pc = 0x1003da) : Safe x ie st d f k (Done.hand ie s) := by
  induction n generalizing s k with
  | zero =>
    obtain rfl : s = v := path
    unfold Done.hand
    rw [ite_eq_left pc]
    exact scrub_safe ..
  | succ n ih =>
    obtain ⟨a,u,e,rest⟩ := path
    have lo := a.lo
    have hi := a.hi
    have away : s.pc ≠ 0x1003da := by omega
    have skip : ¬packet s.pc := by unfold packet Submit.site; omega
    simp only [Done.hand, ite_eq_right away]
    cases k with
    | zero =>
      refine ⟨rfl, fun y h => ?_⟩
      rw [Done.runAt] at h
      cases h
      exact skip
    | succ k =>
      have off : ¬Done.Site s.pc := by unfold Done.Site; omega
      unfold Safe
      rw [cpu, step, ite_eq_right skip, Done.runAt, Done.stepAt, Done.tick,
        ite_eq_right off, Mask.advance, ite_eq_right (by omega), e]
      exact ih (k := k) rest

theorem post_eq {x ie st d f n s v k} (path : Mask.Trail st d n s v)
    (pc : v.pc = 0x1003da) :
    cpu x ie st d f k (Done.hand ie s) = Done.runAt x ie st d f k (Done.hand ie s) :=
  (post_safe path pc).1

theorem after_return {x ie st d f n s v k t} (path : Mask.Trail st d n s v)
    (pc : v.pc = 0x1003da) (r : Done.runAt x ie st d f k (Done.hand ie s) = some t) :
    cpu x ie st d f k (Done.hand ie s) = some t ∧ (∀ y, t = .active y → ¬packet y.pc) :=
  ⟨(post_eq path pc).trans r, fun y h =>
    (post_safe (x := x) (ie := ie) (f := f) (k := k) path pc).2 y (h ▸ r)⟩

#print axioms post_eq
#print axioms after_return
end FormLang.Architecture.ServiceResidentWitnessElf.Relay
