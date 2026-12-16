import FormLang.Architecture.ServiceResidentRelayDefs

namespace FormLang.Architecture.ServiceResidentWitnessElf.Relay
open Backend.X64
open ServicePilotWirePoll (Status)
open ServiceResidentWipe ServiceResidentBus
open Enroll (S machine)
open Done (State)
open Done.Bus (install memory merge)
open Enroll.Fabric (overlay)

theorem initial_step {ram cpu0 plan x ie st d f v n} (boot : Startup.Run ram cpu0 plan x)
    (r : Done.launch x ie st d f n = some v) (other : ∀ s, v = .active s → s.pc ≠ 0x11e4c0) :
    step x ie st d f v = Done.stepAt x ie st d f v := by
  cases Done.Bus.reached boot r with
  | before | scrub => rfl
  | @active _ _ _ _ t a p live _ =>
    have off : ¬packet t.pc := by
      unfold packet Submit.site
      rcases Done.Bus.covered a p with exit | mask | tx | park
      · exact False.elim (exit.elim live (other t rfl))
      · have hi := mask.hi
        omega
      · have code := tx.code
        unfold Done.Site at code
        omega
      · rw [park.pc]; decide
    rw [step, ite_eq_right off]

private theorem cpu_add (x : XSt) (ie : Bool) (st d : Status) (f : Mask.Supply) (n k : Nat) (s : State) :
    cpu x ie st d f (n+k) s = (cpu x ie st d f n s).bind (cpu x ie st d f k) := by
  induction n generalizing s with
  | zero => rw [Nat.zero_add,cpu]; rfl
  | succ n ih =>
    rw [Nat.succ_add,cpu,cpu]
    cases step x ie st d f s with
    | none => rfl
    | some t => exact ih t

theorem initial {ram cpu0 plan x ie st d f v n} (boot : Startup.Run ram cpu0 plan x)
    (r : Done.launch x ie st d f n = some v) : launch x ie st d f n = some v := by
  induction n generalizing v with
  | zero => exact r
  | succ n ih =>
    unfold Done.launch at r
    rw [Done.runAt_add] at r
    obtain ⟨u,p,q⟩ := Option.bind_eq_some_iff.mp r
    have other : ∀ s, u = .active s → s.pc ≠ 0x11e4c0 := by
      rintro s rfl pc
      have off : ¬Done.Site s.pc := by rw [pc]; decide
      have call : s.pc ≠ 0x1005f9 := by rw [pc]; decide
      have stop : Mask.stopped s.pc := by rw [pc]; decide
      rw [Done.runAt, Done.stepAt, Done.tick, ite_eq_right off, Mask.advance, ite_eq_right call,
        Mask.step, ite_eq_left stop] at q
      contradiction
    have pre := ih p
    unfold launch at pre ⊢
    rw [cpu_add,pre]
    change cpu x ie st d f 1 u = some v
    rw [cpu,initial_step boot (n := n) p other]
    rw [Done.runAt] at q
    exact q

#print axioms initial_step
#print axioms initial

end FormLang.Architecture.ServiceResidentWitnessElf.Relay
