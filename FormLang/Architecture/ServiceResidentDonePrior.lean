import FormLang.Architecture.ServiceResidentDoneChain

namespace FormLang.Architecture.ServiceResidentWitnessElf.Done
open Backend.X64 Sys.KResident
open ServicePilotWirePoll (Status)
open Enroll (S Core machine point)

/-- Successful enrollment steps cannot start at the drive handoff. -/
theorem before_run {x ie st d f n s t} (p : Enroll.runAt x ie st d n s = some t) :
    runAt x ie st d f n (arrive s) = some (arrive t) := by
  induction n generalizing s with
  | zero =>
    rw [Enroll.runAt, Option.some.injEq] at p
    rw [runAt, p]
  | succ n ih =>
    rw [Enroll.runAt] at p
    cases hs : Enroll.stepAt x ie st d s with
    | none => rw [hs] at p; contradiction
    | some u =>
      have live : arrive s = .before s := by
        cases s with
        | prior | refusal => rfl
        | header v =>
          rw [arrive, ite_eq_right]
          intro stop
          rw [Enroll.stepAt, Enroll.step, ite_eq_left (show Enroll.stopped v.pc from Or.inl stop)] at hs
          contradiction
      rw [hs] at p
      rw [runAt, live, stepAt, hs]
      exact ih (s := u) p

/-- The drive transfers to scrub only after its last successful instruction. -/
theorem active_run {x ie st d f n s t} (p : drive st d f n s = some t) :
    runAt x ie st d f n (hand ie s) = some (hand ie t) := by
  induction n generalizing s with
  | zero =>
    rw [drive, Option.some.injEq] at p
    rw [runAt, p]
  | succ n ih =>
    rw [drive] at p
    cases hs : tick st d f s with
    | none => rw [hs] at p; contradiction
    | some u =>
      have live : s.pc ≠ 0x1003da := by
        intro stop
        have off : ¬ Site s.pc := by rw [stop]; decide
        rw [tick, ite_eq_right off, Mask.advance, ite_eq_right (by omega), Mask.step,
          ite_eq_left (show Mask.stopped s.pc from Or.inr (Or.inl stop))] at hs
        contradiction
      rw [hs] at p
      rw [runAt, show hand ie s = .active s from ite_eq_right live, stepAt, hs]
      exact ih (s := u) p

#print axioms before_run
#print axioms active_run
end FormLang.Architecture.ServiceResidentWitnessElf.Done
