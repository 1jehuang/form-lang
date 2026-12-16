import FormLang.Architecture.ServiceResidentEnrollChain

namespace FormLang.Architecture.ServiceResidentWitnessElf.Enroll
open Backend.X64 Sys.KResident
open ServicePilotWirePoll (Status)

/-- Successful nonce steps cannot start at the header handoff. -/
theorem prior_run {x ie st d n s t} (a : Nonce.runAt x ie st d n s = some t) :
    runAt x ie st d n (enter s) = some (enter t) := by
  induction n generalizing s with
  | zero =>
    rw [Nonce.runAt, Option.some.injEq] at a
    rw [runAt, a]
  | succ n ih =>
    rw [Nonce.runAt] at a
    cases hs : Nonce.stepAt x ie st d s with
    | none => rw [hs] at a; contradiction
    | some u =>
      have live : enter s = .prior s := by
        cases s with
        | prior | refusal => rfl
        | intake p v =>
          rw [enter, ite_eq_right]
          intro stop
          rw [Nonce.stepAt, Nonce.step, ite_eq_left (show Nonce.stopped v.pc from Or.inl stop)] at hs
          contradiction
      rw [hs] at a
      rw [runAt, live, stepAt, hs]
      exact ih (s := u) a

/-- The header transfers to refusal only after its last successful instruction. -/
theorem header_run {x ie st d n s t} (a : run st d n s = some t) :
    runAt x ie st d n (hand ie s) = some (hand ie t) := by
  induction n generalizing s with
  | zero =>
    rw [run, Option.some.injEq] at a
    rw [runAt, a]
  | succ n ih =>
    rw [run] at a
    cases hs : step st d s with
    | none => rw [hs] at a; contradiction
    | some u =>
      have live : s.pc ≠ 0x1003da := by
        intro stop
        rw [step, ite_eq_left (show stopped s.pc from Or.inr stop)] at hs
        contradiction
      rw [hs] at a
      rw [runAt, show hand ie s = .header s from ite_eq_right live, stepAt, hs]
      exact ih (s := u) a

#print axioms prior_run
#print axioms header_run
end FormLang.Architecture.ServiceResidentWitnessElf.Enroll
