import FormLang.Architecture.ServiceResidentDeclineMask
import FormLang.Architecture.ServiceResidentSubmitPure

namespace FormLang.Architecture.ServiceResidentWitnessElf.Submit
open Backend.X64
open ServicePilotWirePoll (Status)
open Sys.KResident hiding store
open Enroll (S Core machine point)
open ServiceResidentPacked (store write base place)

open Traffic (Walk Poll receive)
open ServiceResident.Raw (Follows Oversize)

/-- At search entry the resident decision has not incurred any cleanup ticks. -/
theorem reached {ram x h st d f s n v} (a : Enroll.Started ram x st d h s)
    (p : Done.Decision ram x h st d f s n v) (pc : v.pc = 0x11e4c0) :
    (∃ lo, Done.Choice st d f s lo v) ∧ Mask.pair d s ≠ 0 ∧ Enroll.Prepared ram x h v ∧
    ∀ ie, Done.Finished x ie st d f (Enroll.price s.reads h + n) (.active v) := by
  have live : v.pc ≠ 0x1003da := by rw [pc]; decide
  have finish := p.final a
  simp only [Done.extra, Done.finalState, ite_eq_right live, Nat.add_zero] at finish
  cases p with
  | refused _ _ r => exact False.elim (live r.pc)
  | stop _ _ r _ => exact False.elim (live r.toEnd.pc)
  | search pick nz _ prepared => exact ⟨⟨_, pick⟩, nz, prepared, finish⟩

#print axioms reached

end FormLang.Architecture.ServiceResidentWitnessElf.Submit
