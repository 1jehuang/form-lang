import FormLang.Architecture.ServiceResidentHelloRun

namespace FormLang.Architecture.ServiceResidentWitnessElf.Hello
open ServicePilotWirePoll (Status)

variable {m : Prime.Mem} {st : Status} {n : Nat} {s t : S}

theorem past (h : run m st n s = some t) (stop : stopped t.pc) (k : Nat)
    (gt : n < k) : run m st k s = none := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt gt
  rw [Nat.add_assoc, run_add, h]
  change run m st (d+1) t = none
  rw [run, show step m st t = none by unfold step; rw [ite_eq_left stop]]
  rfl

theorem «exact» (h : run m st n s = some t) (stop : stopped t.pc) (k : Nat) :
    (∃ u, run m st k s = some u ∧ stopped u.pc) ↔ k = n := by
  constructor
  · rintro ⟨u, hu, done⟩
    rcases Nat.lt_trichotomy k n with lt | eq | gt
    · rw [past hu done n lt] at h
      contradiction
    · exact eq
    · rw [past h stop k gt] at hu
      contradiction
  · rintro rfl
    exact ⟨t, h, stop⟩

private theorem step_effect (h : step m st s = some t) :
    s.reads ≤ t.reads ∧ ∃ a, t.sent = s.sent ++ a := by
  unfold step at h
  split at h
  · contradiction
  cases hf : fetch m s.pc with
  | none => rw [hf] at h; contradiction
  | some p =>
    obtain ⟨op, w⟩ := p
    rw [hf] at h
    change (if port s op then some (act m st op w s) else none) = some t at h
    split at h <;> simp only [Option.some.injEq, reduceCtorEq] at h
    subst t
    cases op
    case input => exact ⟨Nat.le_succ _, [], (List.append_nil _).symm⟩
    case write => exact ⟨Nat.le_refl _, [s.ax.toUInt8], rfl⟩
    all_goals exact ⟨Nat.le_refl _, [], (List.append_nil _).symm⟩

private theorem run_effect (h : run m st n s = some t) :
    s.reads ≤ t.reads ∧ ∃ a, t.sent = s.sent ++ a := by
  induction n generalizing s with
  | zero =>
    rw [run, Option.some.injEq] at h
    subst t
    exact ⟨Nat.le_refl _, [], (List.append_nil _).symm⟩
  | succ n ih =>
    rw [run] at h
    cases hs : step m st s with
    | none => rw [hs] at h; contradiction
    | some u =>
      rw [hs] at h
      obtain ⟨a, x, hx⟩ := step_effect hs
      obtain ⟨b, y, hy⟩ := ih (s := u) h
      exact ⟨Nat.le_trans a b, x ++ y, by rw [hy, hx, List.append_assoc]⟩

theorem «prefix» (h : run m st n s = some t) (k : Nat) (le : k ≤ n) :
    ∃ u, run m st k s = some u ∧ run m st (n-k) u = some t ∧
      s.reads ≤ u.reads ∧ u.reads ≤ t.reads ∧
      (∃ pre, u.sent = s.sent ++ pre) ∧ (∃ post, t.sent = u.sent ++ post) := by
  rw [← Nat.add_sub_of_le le, run_add] at h
  cases hu : run m st k s with
  | none => rw [hu] at h; contradiction
  | some u =>
    rw [hu] at h
    have rest : run m st (n-k) u = some t := h
    exact ⟨u, rfl, rest, (run_effect hu).1, (run_effect rest).1,
      (run_effect hu).2, (run_effect rest).2⟩

#print axioms «exact»
#print axioms past
#print axioms «prefix»
end FormLang.Architecture.ServiceResidentWitnessElf.Hello
