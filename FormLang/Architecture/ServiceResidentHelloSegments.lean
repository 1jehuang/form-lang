import FormLang.Architecture.ServiceResidentHelloChain

namespace FormLang.Architecture.ServiceResidentWitnessElf.Hello

/-- A successful setup segment can reach the handoff only on its last step. -/
theorem setup_run {x : Backend.X64.XSt} {ie st n s t} (h : Prime.run n s = some t) :
    runAt x ie st n (enter s) = some (enter t) := by
  induction n generalizing s with
  | zero =>
    rw [Prime.run, Option.some.injEq] at h
    rw [runAt, h]
  | succ n ih =>
    rw [Prime.run] at h
    cases hs : Prime.step s with
    | none => rw [hs] at h; contradiction
    | some u =>
      have live : s.pc ≠ 0x11e1e2 := by
        intro stop
        rw [Prime.step, ite_eq_left stop] at hs
        contradiction
      rw [hs] at h
      rw [runAt, show enter s = .setup s from ite_eq_right live, stepAt, hs]
      exact ih (s := u) h

/-- The serial projection refuses another step after returning to the caller. -/
theorem serial_run {x : Backend.X64.XSt} {ie st n} {p : Prime.S} {s t}
    (h : run p.mem st n s = some t) :
    runAt x ie st n (hand x ie p s) = some (hand x ie p t) := by
  induction n generalizing s with
  | zero =>
    rw [run, Option.some.injEq] at h
    rw [runAt, h]
  | succ n ih =>
    rw [run] at h
    cases hs : step p.mem st s with
    | none => rw [hs] at h; contradiction
    | some u =>
      have live : s.pc ≠ 0x1003da := by
        intro stop
        rw [step, ite_eq_left (show stopped s.pc from Or.inr stop)] at hs
        contradiction
      rw [hs] at h
      rw [runAt, show hand x ie p s = .serial p s from ite_eq_right live, stepAt, hs]
      exact ih (s := u) h

#print axioms setup_run
#print axioms serial_run
end FormLang.Architecture.ServiceResidentWitnessElf.Hello
