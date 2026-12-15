import FormLang.Architecture.ServicePlatformStep

namespace FormLang.Architecture.ServicePlatformStepCuts
open Backend.X64 BootByteWalk ServicePlatformStep

theorem stop (x : XSt) : step 0x10011b x = none := by
  have h : fetch 0x10011b x = none := by simp [fetch, decodeWindow]
  simp [step, h, applyDecoded]

/-- Determinism forces any trace to follow the certified path up to the stop PC. -/
theorem every {ram pc x z k p y n} (full : Path ram pc x 0x10011b z k)
    (other : ServicePlatformStep.Trace pc x p y n) :
    n ≤ k ∧ Path ram pc x p y n ∧ Path ram p y 0x10011b z (k-n) ∧
    (n < k → Safe ram p y) ∧ (n = k → p = 0x10011b ∧ y = z) := by
  induction other generalizing k with
  | refl =>
    cases full with
    | refl => exact ⟨Nat.le_refl _, .refl, .refl, by simp, fun _ => ⟨rfl, rfl⟩⟩
    | cons a b t => exact ⟨Nat.zero_le _, .refl, .cons a b t, fun _ => a, by simp⟩
  | cons _ h _ ih =>
    cases full with
    | refl => rw [stop] at h; contradiction
    | cons a b t =>
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (h.symm.trans b))
      obtain ⟨le, pre, post, safe, done⟩ := ih t
      exact ⟨Nat.succ_le_succ le, .cons a h pre, by rwa [Nat.succ_sub_succ_eq_sub],
        fun lt => safe (Nat.lt_of_succ_lt_succ lt), fun eq => done (Nat.succ.inj eq)⟩

theorem trace {ram pc x q z k} (full : Path ram pc x q z k) : ServicePlatformStep.Trace pc x q z k := by
  induction full with
  | refl => exact .refl
  | cons _ h _ ih => exact .cons trivial h ih

theorem at_length {ram pc x q z k} (full : Path ram pc x q z k) (n : Nat) (le : n ≤ k) :
    ∃ p y, ServicePlatformStep.Trace pc x p y n := by
  induction full generalizing n with
  | refl => obtain rfl := Nat.eq_zero_of_le_zero le; exact ⟨_, _, .refl⟩
  | cons _ h _ ih =>
    cases n with
    | zero => exact ⟨_, _, .refl⟩
    | succ n =>
      obtain ⟨p, y, t⟩ := ih n (Nat.le_of_succ_le_succ le)
      exact ⟨p, y, .cons trivial h t⟩

end FormLang.Architecture.ServicePlatformStepCuts
