import FormLang.Stage2.TermKernelRun

/-!
Necessary guards of the decoded action machine. These hold for arbitrary
pre-states, not just the run from the empty state. In particular no invalid
transition is justified by the claim that its inputs are unreachable.
-/
namespace FormLang.Stage2.TermKernel

variable {fuel op arg : Nat} {s t : State}

theorem step_iff : step fuel s op arg = some t ↔
    s.sp ≤ 524282 ∧ dispatch fuel s op arg = some t := by
  by_cases cap : s.sp ≤ 524282 <;> simp [step, cap]

theorem command_guard (ok : step fuel s op arg = some t) :
    op ≤ 8 ∧ (3 ≤ op → arg = 0) ∧ (op = 0 → arg ≤ 31) := by
  have hit := (step_iff.mp ok).2
  unfold dispatch at hit
  split at hit <;> try contradiction
  · split at hit <;> try contradiction
    simp_all
  all_goals simp

theorem local_guard (ok : step fuel s 1 arg = some t) :
    0 < arg ∧ arg ≤ 8192 ∧ arg ≤ s.binders.length ∧
    ∃ b, s.binders[arg-1]? = some b ∧ t = s.push ⟨.var arg, b.domain.shift arg 0⟩ := by
  have hit := (step_iff.mp ok).2
  cases arg with
  | zero => contradiction
  | succ i =>
    rw [dispatch] at hit
    split at hit <;> try contradiction
    rename_i le
    obtain ⟨b, lookup, eq⟩ := Option.bind_eq_some_iff.mp hit
    obtain ⟨bound,_⟩ := List.getElem?_eq_some_iff.mp lookup
    cases eq
    exact ⟨Nat.succ_pos i, le, bound, b, lookup, rfl⟩

theorem global_guard (ok : step fuel s 2 arg = some t) :
    0 < arg ∧ arg ≤ s.globals.length ∧
    ∃ d, s.globals[arg-1]? = some d ∧ t = s.push ⟨d.witness, d.target⟩ := by
  have hit := (step_iff.mp ok).2
  cases arg with
  | zero => contradiction
  | succ i =>
    rw [dispatch] at hit
    obtain ⟨d, lookup, eq⟩ := Option.bind_eq_some_iff.mp hit
    obtain ⟨bound,_⟩ := List.getElem?_eq_some_iff.mp lookup
    cases eq
    exact ⟨Nat.succ_pos i, bound, d, lookup, rfl⟩

/-- Open cannot steal a suspended operand. It pops one domain and sets
the new floor at the resulting stack pointer. -/
theorem bind_guard (ok : step fuel s 3 0 = some t) :
    s.floor + 2 ≤ s.sp ∧ s.binders.length < 8192 ∧ t.floor + 2 = s.sp ∧ t.sp = t.floor := by
  have hit := (step_iff.mp ok).2
  rw [dispatch, State.bind] at hit
  split at hit <;> try contradiction
  rename_i a level rest stack
  split at hit <;> try contradiction
  rename_i depth
  cases hit
  refine ⟨?_, depth, ?_, rfl⟩
  · simp only [State.sp, stack, List.length_cons]
    omega
  · simp only [State.sp, State.floor, stack, List.length_cons, List.map_cons, List.sum_cons]
    omega

/-- Exactly one result above the saved floor. Replacing that operand with
the Pi or lambda restores the prior floor without moving the stack pointer. -/
theorem close_guard (cmd : op = 4 ∨ op = 5) (ok : step fuel s op 0 = some t) :
    s.binders.length = t.binders.length + 1 ∧ s.sp = s.floor + 2 ∧ t.sp = s.sp := by
  have hit := (step_iff.mp ok).2
  rcases cmd with rfl | rfl
  · rw [dispatch, State.closePi] at hit
    split at hit <;> try contradiction
    rename_i b bs body level ctx stack
    cases hit
    simp only [State.sp, State.floor, ctx, stack, List.length_cons, List.map_cons, List.sum_cons,
      List.length_nil, true_and]
    omega
  · rw [dispatch, State.closeLam] at hit
    split at hit <;> try contradiction
    rename_i b bs body ty ctx stack
    cases hit
    simp only [State.sp, State.floor, ctx, stack, List.length_cons, List.map_cons, List.sum_cons,
      List.length_nil, true_and]
    omega

/-- Exact domain equality, not subtyping. Both operands must be active. -/
theorem apply_guard (ok : step fuel s 6 0 = some t) :
    s.floor + 4 ≤ s.sp ∧ ∃ x f a b rest, s.stack = ⟨x,a⟩ :: ⟨f,.pi a b⟩ :: rest := by
  have hit := (step_iff.mp ok).2
  rw [dispatch, State.apply] at hit
  split at hit <;> try contradiction
  rename_i x ty f a b rest stack
  split at hit <;> try contradiction
  rename_i eq
  cases Term.same_iff.mp eq
  refine ⟨?_, _, _, _, _, _, stack⟩
  simp only [State.sp, stack, List.length_cons]
  omega

def Kind.opcode : Kind → Nat
  | .defn => 7
  | .thm => 8

theorem commit_iff {k : Kind} : step fuel s k.opcode 0 = some t ↔
    s.sp ≤ 524282 ∧ s.binders = [] ∧ s.globals.length < 16384 ∧
    ∃ a w u, s.stack = [⟨w,a⟩, ⟨a,.sort u⟩] ∧ (k = .thm → u = 0) ∧
      t = ⟨s.globals ++ [⟨k,u,a,w⟩], [], []⟩ := by
  have dispatch_eq : dispatch fuel s k.opcode 0 = s.commit k := by cases k <;> rfl
  rw [step_iff, dispatch_eq]
  constructor
  · rintro ⟨cap, hit⟩
    unfold State.commit at hit
    split at hit <;> try contradiction
    rename_i value ty target level ctx stack
    split at hit <;> try contradiction
    rename_i guard
    cases Term.same_iff.mp guard.2.2
    cases hit
    exact ⟨cap, ctx, guard.1, _, _, _, stack, guard.2.1, rfl⟩
  · rintro ⟨cap, ctx, bound, a, w, u, stack, level, rfl⟩
    refine ⟨cap, ?_⟩
    unfold State.commit
    rw [ctx, stack]
    exact ite_eq_left ⟨bound, level, Term.same_iff.mpr rfl⟩

end FormLang.Stage2.TermKernel
