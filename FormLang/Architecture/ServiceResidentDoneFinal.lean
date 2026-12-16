import FormLang.Architecture.ServiceResidentDoneOutcome
import FormLang.Architecture.ServiceResidentDoneWhole
import FormLang.Architecture.ServiceResidentDoneReplay
import FormLang.Architecture.ServiceResidentDoneIdle

namespace FormLang.Architecture.ServiceResidentWitnessElf.Done
open Backend.X64 Sys.KResident
open ServicePilotWirePoll (Status)
open Enroll (S Core machine point)

open ServiceResidentWipe
variable {ram x h s st d f n t ok}

/-- Charge cleanup only at a real return and use the actual returned EAX. -/
def extra (t : S) := if t.pc = 0x1003da then Scrub.cost (decide (t.ax = 1)) else 0

def finalState (t : S) : State :=
  if t.pc = 0x1003da then .scrub t (last t (decide (t.ax = 1))) else .active t

theorem End.finished (e : End x st d f s n t ok) (a : Enroll.Started ram x st d h s)
    (ie : Bool) : Finished x ie st d f (Enroll.price s.reads h + (n + Scrub.cost ok))
      (.scrub t (last t ok)) := by
  obtain ⟨run,term⟩ := e.whole a ie
  exact Done.finished run term

theorem End.final (e : End x st d f s n t ok) (a : Enroll.Started ram x st d h s)
    (ie : Bool) : Finished x ie st d f (Enroll.price s.reads h + (n + extra t)) (finalState t) := by
  have flag : decide (t.ax = 1) = ok := by rw [e.result]; cases ok <;> rfl
  rw [extra,finalState,ite_eq_left e.pc,ite_eq_left e.pc,flag]
  exact e.finished a ie

/-- The first exit is either entry to nonempty search or the real scrub OUT.
The common epilogue and cleanup do not introduce any synthetic ticks. -/
theorem Decision.final (p : Decision ram x h st d f s n t) (a : Enroll.Started ram x st d h s)
    (ie : Bool) : Finished x ie st d f (Enroll.price s.reads h + (n + extra t)) (finalState t) := by
  cases p with
  | refused _ _ r => exact r.final a ie
  | stop _ _ r _ => exact r.toEnd.final a ie
  | @search lo t pick _ pc _ =>
    have live : t.pc ≠ 0x1003da := by rw [pc]; decide
    have path := (Flow.cpu pick.mask.path).whole a ie
    rw [hand,ite_eq_right live] at path
    rw [extra,finalState,ite_eq_right live,ite_eq_right live,Nat.add_zero]
    exact finished path pc

/-- Missing IRQ0 yields a last defined cut but never a terminal output. -/
theorem unavailable (a : Enroll.Started ram x st d h s) (p : Mask.Stuck st d f s n t)
    (ie : Bool) : ∀ k u, launch x ie st d f k = some u → ¬Terminal u := by
  obtain ⟨path,no,past⟩ := stalled a p ie
  intro k u run term
  have c := finished run term
  rcases Nat.lt_trichotomy k (Enroll.price s.reads h + n) with lt | eq | gt
  · rw [c.past _ lt] at path
    contradiction
  · rw [eq,path] at run
    exact no (Option.some.inj run.symm ▸ term)
  · rw [past _ gt] at run
    contradiction

#print axioms End.finished
#print axioms End.final
#print axioms Decision.final
#print axioms unavailable

end FormLang.Architecture.ServiceResidentWitnessElf.Done
