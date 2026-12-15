import FormLang.Architecture.ServicePlatformDoneStop

/-! A DONE cut depends only on the device prefix consumed by that cut. -/
namespace FormLang.Architecture.ServicePlatformSerialSuffix
open ServicePlatformDoneStep

private theorem single {lsr s t} (h : step lsr s = some t) :
    (s.reads ≤ t.reads ∧ t.reads ≤ s.reads + 1) ∧
    ∀ other : Nat → Nat, (∀ k, k < t.reads → other k = lsr k) → step other s = some t := by
  unfold step at *
  split at h
  · rename_i range
    simp only [ite_eq_left range]
    simp only [bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at h ⊢
    obtain ⟨⟨op, k⟩, code, rfl⟩ := h
    constructor
    · cases op <;> first | exact ⟨Nat.le_refl _, Nat.le_succ _⟩ | exact ⟨Nat.le_succ _, Nat.le_refl _⟩
    · intro other agree
      refine ⟨(op, k), code, ?_⟩
      cases op <;> try rfl
      simp only [BootSerialReturn.exec, agree s.reads (Nat.lt_succ_self _)]
  · rename_i range
    simp only [ite_eq_right range]
    constructor
    · simp only [bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at h
      obtain ⟨_, _, ⟨op, k⟩, _, rfl⟩ := h
      cases op <;> exact ⟨Nat.le_refl _, Nat.le_succ _⟩
    · exact fun _ _ => h

theorem bounds {lsr s t n} (p : Path lsr s t n) :
    s.reads ≤ t.reads ∧ t.reads ≤ s.reads + n := by
  induction p with
  | refl => exact ⟨Nat.le_refl _, Nat.le_refl _⟩
  | step h _ ih => have := (single h).1; omega

theorem path {lsr s t n} (p : Path lsr s t n) {other : Nat → Nat}
    (agree : ∀ k, k < t.reads → other k = lsr k) : Path other s t n := by
  induction p with
  | refl => exact .refl _
  | step h tail ih =>
    exact .step ((single h).2 other fun k lt => agree k (Nat.lt_of_lt_of_le lt (bounds tail).1)) (ih agree)

private theorem of_run {lsr n s t} (ok : run lsr n s = some t) : Path lsr s t n := by
  induction n generalizing s with
  | zero => simp only [run, Option.some.injEq] at ok; subst t; exact .refl _
  | succ n ih =>
    rw [run, Option.bind_eq_some_iff] at ok
    obtain ⟨_, h, rest⟩ := ok
    exact .step h (ih rest)

theorem sound {lsr n s t} (ok : ServicePlatformDoneStop.attempt lsr n s = some t) :
    Path lsr s t n ∧ t.pc = 0x10106a ∧ t.log.getLast? = some (.wr 0xf4 16) := by
  simp only [ServicePlatformDoneStop.attempt, bind, Option.bind_eq_some_iff, pure,
    Option.some.injEq] at ok
  obtain ⟨_, exec, _, check, rfl⟩ := ok
  refine ⟨of_run exec, ?_⟩
  unfold guard at check
  split at check
  · assumption
  · contradiction

#print axioms bounds
#print axioms path
#print axioms sound
end FormLang.Architecture.ServicePlatformSerialSuffix
