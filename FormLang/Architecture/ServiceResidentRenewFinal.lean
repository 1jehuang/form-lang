import FormLang.Architecture.ServiceResidentRenewDecision

namespace FormLang.Architecture.ServiceResidentWitnessElf.Renew
open Backend.X64
open ServicePilotWirePoll (Status)
open Enroll (S Core machine point)
open Packet (Code)
open Sys.KResident (putLE Entry)

private theorem finishReturn {x st d f s n t ok} (e : Done.End x st d f s n t ok)
    (ie : Bool) : Done.runAt x ie st d f (n + Done.extra t) (Done.hand ie s) =
      some (Done.finalState t) ∧ Done.Terminal (Done.finalState t) := by
  have flag : decide (t.ax = 1) = ok := by rw [e.result]; cases ok <;> rfl
  rw [Done.extra, Done.finalState, ite_eq_left e.pc, ite_eq_left e.pc, flag]
  refine ⟨e.terminal ie, ?_⟩
  change (Done.last t ok).out ≠ none
  rw [e.out]
  exact Option.some_ne_none _

/-- Continue directly from the resident mask, charging cleanup only on return. -/
theorem Decision.final {x count st d f s n t} (p : Decision x count st d f s n t)
    (ie : Bool) : Done.runAt x ie st d f (n + Done.extra t) (Done.hand ie s) =
      some (Done.finalState t) ∧ Done.Terminal (Done.finalState t) := by
  cases p with
  | refused _ _ r => exact finishReturn r ie
  | stop _ _ r _ => exact finishReturn r.toEnd ie
  | @search lo t pick _ pc =>
    have live : t.pc ≠ 0x1003da := by rw [pc]; decide
    have path := Done.active_run (x := x) (ie := ie) (Done.Flow.cpu pick.mask.path).run
    have dest : Done.hand ie t = .active t := by rw [Done.hand, ite_eq_right live]
    rw [dest] at path
    rw [Done.extra, Done.finalState, ite_eq_right live, ite_eq_right live, Nat.add_zero]
    exact ⟨path, pc⟩

#print axioms Decision.final

end FormLang.Architecture.ServiceResidentWitnessElf.Renew
