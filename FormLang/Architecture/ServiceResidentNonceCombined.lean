import FormLang.Architecture.ServiceResidentNonceChain

namespace FormLang.Architecture.ServiceResidentWitnessElf.Nonce

/-- Successful greeting steps cannot start at the RX handoff. -/
theorem prior_run {x ie st d n s t} (a : Hello.runAt x ie st n s = some t) :
    runAt x ie st d n (enter x s) = some (enter x t) := by
  induction n generalizing s with
  | zero =>
    rw [Hello.runAt, Option.some.injEq] at a
    rw [runAt, a]
  | succ n ih =>
    rw [Hello.runAt] at a
    cases hs : Hello.stepAt x ie st s with
    | none => rw [hs] at a; contradiction
    | some u =>
      have live : enter x s = .prior s := by
        cases s with
        | setup | scrub => rfl
        | serial p v =>
          rw [enter, ite_eq_right]
          intro stop
          rw [Hello.stepAt, Hello.step, ite_eq_left (show Hello.stopped v.pc from Or.inl stop)] at hs
          contradiction
      rw [hs] at a
      rw [runAt, live, stepAt, hs]
      exact ih (s := u) a

/-- RX transfers to refusal only after its last successful instruction. -/
theorem receive_run {x ie st d n p s t} (a : run st d n s = some t) :
    runAt x ie st d n (hand x ie p s) = some (hand x ie p t) := by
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
      rw [runAt, show hand x ie p s = .intake p s from ite_eq_right live, stepAt, hs]
      exact ih (s := u) a

#print axioms prior_run
#print axioms receive_run
end FormLang.Architecture.ServiceResidentWitnessElf.Nonce
