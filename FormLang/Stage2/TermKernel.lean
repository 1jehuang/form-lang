import FormLang.Stage2.TermKernelDepth

/-!
# Derivations and failure positions for the ordered term-action ABI

`check_sound`, `check_slot` and `verify_theorem` give closed declarative
judgments for all commits. Here `no_forward_reference` links a raw global
read to an *already committed* row in the very same input. `committed_at`
identifies the target and witness on the stack at a selected commit, and
`reject_iff` accounts for the first failing declaration on an exact frame.
`hosted_of_small` preserves every row on increasing both profile bounds.

This is a refinement of the executable, decoded action algorithm to typing,
not a proof of consistency, completeness or execution of the guest. In
particular the parser, address representation and guest resource bounds
are not hypotheses silently discharged by a successful `check`.
-/
namespace FormLang.Stage2.TermKernel

variable {m : Mode} {fuel op arg count i declared : Nat} {s : State}
  {actions pre post : List Nat} {ds : List Decl}

/-- The committed count at every pair boundary is determined by the past
wire opcodes alone. All stored and suspended terms are checked. -/
theorem prefix_sound (ok : run fuel initial pre = .ok s) :
    s.Valid ∧ s.globals.map Decl.kind = commits pre ∧ s.globals.length = (commits pre).length := by
  have p := run_sound initial_valid ok
  obtain ⟨more,eq,kinds⟩ := p.extension
  change s.globals = more at eq
  rw [← eq] at kinds
  exact ⟨p.valid, kinds, by rw [← kinds, List.length_map]⟩

/-- Cut an accepted word frame at any chosen action. No assumption of an
execution witness, scope table, or expected intermediate state. -/
theorem verified_step (aligned : pre.length % 2 = 0)
    (ok : verifyWith m (count :: (pre ++ op :: arg :: post)) = .ok ds) :
    ∃ s t, run m.depth initial pre = .ok s ∧ step m.depth s op arg = some t ∧
      run m.depth t post = .ok ⟨ds, [], []⟩ := by
  obtain ⟨_,_,ran,_⟩ := verifyWith_ok_iff.mp ok
  obtain ⟨s,past,rest⟩ := run_split aligned ran
  rw [run] at rest
  split at rest <;> try contradiction
  exact ⟨s, _, past, ‹_›, rest⟩

/-- The read at the chosen pair uses the exact earlier, certified row,
expanded transparently even under binders. It survives unchanged in the
final table. A later commit cannot satisfy a forward or self reference. -/
theorem no_forward_reference (aligned : pre.length % 2 = 0)
    (ok : verifyWith m (count :: (pre ++ 2 :: i :: post)) = .ok ds) :
    0 < i ∧ i ≤ (commits pre).length ∧
    ∃ s d, run m.depth initial pre = .ok s ∧ s.globals[i-1]? = some d ∧
      ds[i-1]? = some d ∧ Certified d ∧
      run m.depth (s.push ⟨d.witness, d.target⟩) post = .ok ⟨ds, [], []⟩ := by
  obtain ⟨s,t,past,read,rest⟩ := verified_step aligned ok
  obtain ⟨valid,_,size⟩ := prefix_sound past
  obtain ⟨pos,le,d,lookup,rfl⟩ := global_guard read
  have row := valid.checked.mem (List.mem_of_getElem? lookup)
  obtain ⟨more,eq,_⟩ := (run_sound (step_sound valid read).valid rest).extension
  change ds = s.globals ++ more at eq
  exact ⟨pos, size ▸ le, s, d, past, lookup,
    by rw [eq, List.getElem?_append_left (by omega), lookup], row, rest⟩

/-- No out-of-order reference can pass, even if the suffix would add the
missing declaration. There are no conditions on frame size or final count. -/
theorem reject_forward (aligned : pre.length % 2 = 0)
    (bad : i = 0 ∨ (commits pre).length < i) :
    check (count :: (pre ++ 2 :: i :: post)) declared = false := by
  cases hit : check (count :: (pre ++ 2 :: i :: post)) declared with
  | false => rfl
  | true =>
    obtain ⟨ds, ok, _⟩ := check_sound hit
    obtain ⟨pos, le, _⟩ := no_forward_reference aligned ok
    omega

/-- The exact two operands at a raw commit, the insertion index and the
resulting closed derivations. No later row participates in these proofs. -/
theorem committed_at {k : Kind} (aligned : pre.length % 2 = 0)
    (ok : verifyWith m (count :: (pre ++ k.opcode :: 0 :: post)) = .ok ds) :
    ∃ s d later, run m.depth initial pre = .ok s ∧ s.binders = [] ∧
      s.stack = [⟨d.witness,d.target⟩, ⟨d.target,.sort d.level⟩] ∧ d.kind = k ∧
      ds = s.globals ++ d :: later ∧ ds[(commits pre).length]? = some d ∧ Certified d := by
  obtain ⟨s,t,past,commit,rest⟩ := verified_step aligned ok
  obtain ⟨valid,_,size⟩ := prefix_sound past
  obtain ⟨_,ctx,_,a,w,u,stack,_,rfl⟩ := commit_iff.mp commit
  have after := (step_sound valid commit).valid
  let d : Decl := ⟨k,u,a,w⟩
  have new : Checked (s.globals ++ [d]) := after.checked
  obtain ⟨later,eq,_⟩ := (run_sound after rest).extension
  change ds = (s.globals ++ [d]) ++ later at eq
  rw [List.append_assoc, List.singleton_append] at eq
  refine ⟨s,d,later,past,ctx,stack,rfl,eq,?_,new.mem (by simp)⟩
  rw [eq, ← size, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]
  rfl

/-! ## Failure is local to the first rejected pair or to finalization -/

private theorem run_failure (size : actions.length = 2 * count)
    (err : run fuel s actions = .error i) :
    ∃ pre op arg post mid, actions = pre ++ op :: arg :: post ∧
      run fuel s pre = .ok mid ∧ step fuel mid op arg = none ∧ i = mid.globals.length + 1 := by
  induction count generalizing actions s with
  | zero =>
    have nil : actions = [] := List.length_eq_zero_iff.mp (by omega)
    subst actions
    contradiction
  | succ n ih =>
    match actions with
    | [] | [_] =>
      exfalso
      simp only [List.length_cons, List.length_nil] at size
      omega
    | op :: arg :: rest =>
      rw [run] at err
      cases next : step fuel s op arg with
      | none =>
        rw [next] at err
        cases err
        exact ⟨[], op, arg, rest, s, rfl, rfl, next, rfl⟩
      | some t =>
        rw [next] at err
        simp only [List.length_cons] at size
        obtain ⟨pre,a,b,post,mid,rfl,past,fail,index⟩ := ih (actions := rest) (s := t) (by omega) err
        exact ⟨op :: arg :: pre,a,b,post,mid,rfl,by simp [run, next, past], fail,index⟩

/-- For a well-framed input the error word is exactly one beyond the
number of successful commits. Either the next action fails on the reachable
prefix (its suffix is irrelevant), or the whole run fails a finish guard. -/
theorem reject_iff (cap : count ≤ m.limit) (size : actions.length = 2 * count) :
    verifyWith m (count :: actions) = .error i ↔
    (∃ pre op arg post s, actions = pre ++ op :: arg :: post ∧
      run m.depth initial pre = .ok s ∧ step m.depth s op arg = none ∧
      i = (commits pre).length + 1) ∨
    (∃ s, run m.depth initial actions = .ok s ∧
      ¬(0 < s.globals.length ∧ s.binders = [] ∧ s.stack = []) ∧
      i = (commits actions).length + 1) := by
  rw [verifyWith, ite_eq_left ⟨cap,size⟩]
  constructor
  · intro err
    cases ran : run m.depth initial actions with
    | error n =>
      rw [ran] at err
      cases err
      obtain ⟨pre,op,arg,post,s,eq,past,fail,index⟩ := run_failure size ran
      exact .inl ⟨pre,op,arg,post,s,eq,past,fail,by rw [index, (prefix_sound past).2.2]⟩
    | ok s =>
      rw [ran] at err
      change finish s = .error i at err
      unfold finish at err
      split at err <;> try contradiction
      cases err
      exact .inr ⟨s, rfl, ‹_›, by rw [(prefix_sound ran).2.2]⟩
  · rintro (⟨pre,op,arg,post,s,rfl,past,fail,rfl⟩ | ⟨s,ran,fail,rfl⟩)
    · rw [run_append _ _ _ (run_aligned past), past]
      simp [run, fail, (prefix_sound past).2.2]
    · rw [ran]
      change finish s = _
      rw [finish, ite_eq_right fail, (prefix_sound ran).2.2]

end FormLang.Stage2.TermKernel
