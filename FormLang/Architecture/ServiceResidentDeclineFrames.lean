import FormLang.Architecture.ServiceResidentDeclineReset
import FormLang.Architecture.ServiceResidentSubmitSegment

namespace FormLang.Architecture.ServiceResidentWitnessElf.Submit
open Backend.X64
open ServicePilotWirePoll (Status)
open Sys.KResident hiding store
open Enroll (S Core machine point)
open ServiceResidentPacked (store write base place)
open Traffic (Walk Poll receive)
open ServiceResident.Raw (Follows Oversize)
open ServiceResidentWipe ServiceResidentBus

private theorem advance_scrub {ram cpu plan x ie st d f k r t}
    (boot : Startup.Run ram cpu plan x) (atStart : Done.Bus.Reached x ie st d f r)
    (run : Done.runAt x ie st d f k r = some t) : Done.Bus.Reached x ie st d f t := by
  induction k generalizing r with
  | zero => rw [Done.runAt] at run; cases run; exact atStart
  | succ k ih =>
    rw [Done.runAt] at run
    obtain ⟨_,step,rest⟩ := Option.bind_eq_some_iff.mp run
    exact ih (atStart.next boot step) rest

/-- Exterior frame and ordered wipe prefix at any pure cut from refusal through cleanup. -/
theorem post_frame {ram cpu plan x st d f ie n s v k t}
    (boot : Startup.Run ram cpu plan x) (path : Mask.Trail st d n s v)
    (pc : v.pc = 0x1003da) (fixed : Enroll.Fabric.Fixed x s)
    (map : ServiceResidentBus.Certified (machine v) 0x1003da false 20523)
    (run : Done.runAt x ie st d f k (Done.hand ie s) = some t) :
    (∀ a, ¬Written a → Done.Bus.memory t a = Prime.image x.m.mem a) ∧
    (∀ m, Done.Bus.memory (Done.Bus.install m t) = Nonce.Shared.blend (Done.Bus.memory t) m) ∧
    (Done.Bus.erased t).reverse = (writes resident).take (Done.Bus.erased t).length ∧
    (Done.Bus.erased t).length ≤ 10243 ∧
    Done.Bus.memory t = partialWipe resident (Done.Bus.source t) (Done.Bus.erased t).length := by
  induction n generalizing s k with
  | zero =>
    obtain rfl : s = v := path
    have start : Done.Bus.Reached x ie st d f (Done.hand ie s) := by
      unfold Done.hand
      rw [ite_eq_left pc]
      apply Done.Bus.Reached.scrub fixed
      rw [pc]
      exact ⟨⟨false,map.toMapped⟩,0,rfl⟩
    have a := advance_scrub boot start run
    exact ⟨a.fixed boot,Done.Bus.memory_install boot a,a.erasure boot⟩
  | succ n ih =>
    obtain ⟨a,u,e,rest⟩ := path
    have lo := a.lo
    have hi := a.hi
    have away : s.pc ≠ 0x1003da := by omega
    simp only [Done.hand,ite_eq_right away] at run
    cases k with
    | zero =>
      rw [Done.runAt] at run
      cases run
      exact ⟨fixed,fun m => image m s,rfl,Nat.zero_le _,rfl⟩
    | succ k =>
      have off : ¬Done.Site s.pc := by unfold Done.Site; omega
      rw [Done.runAt,Done.stepAt,Done.tick,ite_eq_right off,Mask.advance,ite_eq_right (by omega),e] at run
      have one : Mask.Trail st d 1 s u := ⟨a,u,e,rfl⟩
      exact ih rest (Done.Bus.fixed fixed (f := f) (.cpu (.cpu one))) run

#print axioms post_frame
end FormLang.Architecture.ServiceResidentWitnessElf.Submit
