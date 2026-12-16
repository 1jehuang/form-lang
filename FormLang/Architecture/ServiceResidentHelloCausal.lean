import FormLang.Architecture.ServiceResidentHelloRun

/-! Status dependence and port guards for successful projected greeting steps. -/
namespace FormLang.Architecture.ServiceResidentWitnessElf.Hello
open ServicePilotWirePoll (Status)

variable {m : Prime.Mem} {st : Status} {n : Nat} {s t : S}

private theorem decoded (h : step m st s = some t) :
    ∃ op k, port s op = true ∧ t = act m st op k s ∧
      ∀ alt, step m alt s = some (act m alt op k s) := by
  unfold step at *
  split at h
  · contradiction
  next go =>
    simp only [ite_eq_right go]
    cases e : fetch m s.pc with
    | none => rw [e] at h; contradiction
    | some p =>
      obtain ⟨op,k⟩ := p
      rw [e] at h
      change (if port s op then some (act m st op k s) else none) = some t at h
      split at h
      · rename_i ok
        exact ⟨op,k,ok,(Option.some.inj h).symm,fun _ => ite_eq_left ok⟩
      · contradiction

theorem dx (h : step m st s = some t) :
    (s.reads < t.reads → s.dx % 65536 = 0x3fd) ∧
    (s.sent ≠ t.sent → s.dx % 65536 = 0x3f8) := by
  obtain ⟨op,k,ok,rfl,_⟩ := decoded h
  cases op <;> constructor
  all_goals first
    | exact fun h => False.elim (Nat.lt_irrefl s.reads h)
    | exact fun h => False.elim (h rfl)
    | exact fun _ => eq_of_beq ok

private theorem replay (h : step m st s = some t) (alt : Status) :
    s.reads ≤ t.reads ∧
    ((s.reads < t.reads → alt s.reads = st s.reads) → step m alt s = some t) := by
  obtain ⟨op,k,_,rfl,fireAlt⟩ := decoded h
  rw [fireAlt]
  cases op <;> try exact ⟨Nat.le_refl _, fun _ => rfl⟩
  refine ⟨Nat.le_succ _, fun eq => ?_⟩
  simp only [act, eq (Nat.lt_succ_self _)]

private theorem replayRun (h : run m st n s = some t) (alt : Status) :
    s.reads ≤ t.reads ∧
    ((∀ i, s.reads ≤ i → i < t.reads → alt i = st i) → run m alt n s = some t) := by
  induction n generalizing s with
  | zero =>
    rw [run] at h
    cases h
    exact ⟨Nat.le_refl _,fun _ => rfl⟩
  | succ n ih =>
    rw [run] at h
    cases e : step m st s with
    | none => rw [e] at h; contradiction
    | some u =>
      rw [e] at h
      obtain ⟨su,first⟩ := replay e alt
      obtain ⟨ut,rest⟩ := ih (s := u) h
      refine ⟨Nat.le_trans su ut,fun agree => ?_⟩
      rw [run,first (fun lt => agree _ (Nat.le_refl _) (Nat.lt_of_lt_of_le lt ut))]
      exact rest (fun i ui => agree i (Nat.le_trans su ui))

theorem causal (h : run m st n s = some t) (alt : Status)
    (agree : ∀ i, s.reads ≤ i → i < t.reads → alt i = st i) : run m alt n s = some t :=
  (replayRun h alt).2 agree

#print axioms causal
#print axioms dx
end FormLang.Architecture.ServiceResidentWitnessElf.Hello
