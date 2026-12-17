import FormLang.Stage2.ImportsGuestLineKeyword

/-!
# The resolver's import handoff

`skip` increments before reading. Its first increment pays for the known
space after the key. The resume store cannot alias either the argument or
the unparsed suffix. No assumption on the validity of that suffix is needed.
-/
namespace FormLang.Stage2.ImportsGuest.Line
open ProofJobs ProofImports SelfHost SelfHost.Stage1
open ProofSource (ascii)

variable {s t u : St} {src row rest name more : Cells} {c : Nat}

namespace Skip

private def next (s : St) (c : Nat) := setReg (setReg s R.p (s.regs R.p+1)) R.ch c

private theorem read (hd : s.mem (s.regs R.p + 1) = c) :
    Run B.skip s (B.skip.drop 2) (next s c) := by
  subst c; exact Run.assign (Run.assign Run.refl)

private theorem again (hd : s.mem (s.regs R.p + 1) = c) (w : white c) :
    Run B.skip s B.skip (next s c) := by
  refine (read hd).trans ?_
  by_cases space : c = 32
  · exact Run.yes (l := .skip) (decide_eq_true space) Run.refl
  have mid := (of_decide_eq_true w).resolve_left space
  exact Run.no (decide_eq_false space) (Run.no (decide_eq_false (Nat.not_lt.mpr mid.1))
    (Run.yes (l := .skip) (decide_eq_true mid.2) Run.refl))

private theorem found (hd : s.mem (s.regs R.p + 1) = c) (w : white c = false) :
    Run B.skip s B.name (next s c) := by
  have nw := of_decide_eq_false w
  refine (read hd).trans (Run.no (decide_eq_false (show c ≠ 32 by omega)) ?_)
  by_cases low : c < 9
  · exact Run.yes (l := .name) (decide_eq_true low) Run.refl
  exact Run.no (decide_eq_false low) (Run.no (decide_eq_false (show ¬ c ≤ 13 by omega))
    (Run.label Run.refl))

private theorem skip {ws cs : Cells} (data : At s.mem (s.regs R.p + 1) (ws ++ c :: cs))
    (spaces : ∀ x ∈ ws, white x) (first : white c = false) :
    ∃ t, Run B.skip s B.intern t ∧ Stable s t ∧ t.regs R.stop = s.regs R.stop ∧
      t.regs R.p = t.regs R.start ∧ t.regs R.start = s.regs R.p + 1 + ws.length := by
  induction ws generalizing s with
  | nil =>
    refine ⟨setReg (next s c) R.start (s.regs R.p + 1),
      (found (s := s) (At_cons.mp data).1 first).trans ?_,
      ⟨⟨rfl,rfl,rfl,rfl,rfl⟩,rfl,rfl,rfl⟩, rfl,rfl,rfl⟩
    exact Run.assign (Run.jump (l := .intern) Run.refl)
  | cons x ws ih =>
    obtain ⟨hd, tl⟩ := At_cons.mp data
    obtain ⟨w, tail⟩ := List.forall_mem_cons.mp spaces
    obtain ⟨t, path, m, stop, p, start⟩ := ih (s := next s x) tl tail
    change t.regs R.start = s.regs R.p + 1 + 1 + ws.length at start
    have firstStep : Stable s (next s x) := ⟨⟨rfl,rfl,rfl,rfl,rfl⟩,rfl,rfl,rfl⟩
    exact ⟨t, (again hd w).trans path, firstStep.trans m, stop, p,
      by rw [List.length_cons]; omega⟩

private def saved (s : St) : St :=
  setReg (store (setReg s R.kind 1) (s.regs R.sp + 1) (s.regs R.p)) R.p (s.regs R.split)

private theorem save (h : Span s row) (kw : key (text row) = ascii "import")
    (pending : s.regs R.pending = 0) (ne : s.regs R.split ≠ s.regs R.stop) :
    Run B.keyword s B.skip (saved s) :=
  (Keyword.reference h kw).trans (Run.no (decide_eq_false (not_not_intro pending))
    (Run.no (decide_eq_false ne) (Run.store (Run.assign (Run.label Run.refl)))))

structure Saved (s t : St) (name : Cells) : Prop extends Frame s t where
  out : t.regs R.out = s.regs R.out
  mem : t.mem = Isa.upd s.mem (s.regs R.sp + 1) (s.regs R.p)
  start : s.regs R.start < t.regs R.start
  p : t.regs R.p = t.regs R.start
  stop : t.regs R.stop = s.regs R.stop
  len : t.regs R.stop = t.regs R.start + name.length
  span : At t.mem (t.regs R.start) name

/-- The implementation reaches `intern` before validating the argument. -/
theorem enter (h : Span s row) (kw : key (text row) = ascii "import")
    (ne : arg (text row) ≠ []) (pending : s.regs R.pending = 0) (stack : s.regs R.sp ≤ 5128) :
    ∃ t, Run B.keyword s B.intern t ∧ Saved s t (arg (text row)) := by
  have parts := words_split (text row)
  have len := congrArg List.length parts
  rw [List.length_append, List.length_append] at len
  have edge := h.split
  have stop := h.stop
  have lo := h.floor
  have gapPos := List.length_pos_iff.mpr (gap_nonempty ne)
  have route := save h kw pending (by omega)
  have data : At (saved s).mem (s.regs R.split) (gap (text row) ++ arg (text row)) := by
    have src := h.text
    rw [← parts, At_append] at src
    rw [edge]
    exact At_upd_out src.2 (.inl (by omega))
  have start : ∃ t, Run B.skip (saved s) B.intern t ∧ Stable (saved s) t ∧
      t.regs R.stop = s.regs R.stop ∧ t.regs R.p = t.regs R.start ∧
      t.regs R.start = s.regs R.split + (gap (text row)).length := by
    have w := gap_white (text row)
    cases e : gap (text row) with
    | nil => exact ((gap_nonempty ne) e).elim
    | cons x xs =>
      rw [e] at w data
      cases a : arg (text row) with
      | nil => exact (ne a).elim
      | cons b bs =>
        rw [a] at data
        obtain ⟨t, path, m, right, p, left⟩ := skip (s := saved s) (ws := xs) (cs := bs)
          (At_cons.mp data).2 (List.forall_mem_cons.mp w).2 (arg_first a)
        change t.regs R.start = s.regs R.split + 1 + xs.length at left
        exact ⟨t, path, m, right, p, by rw [List.length_cons]; omega⟩
  obtain ⟨t, path, m, right, p, left⟩ := start
  have frame : Frame s (saved s) := ⟨rfl,rfl,rfl,rfl,rfl⟩
  refine ⟨t, route.trans path, frame.trans m.toFrame, m.out, m.mem, by omega, p,
    right, by omega, ?_⟩
  rw [m.mem, left]; exact (At_append.mp data).2

end Skip

theorem Advance.input (adv : Advance s t src rest) (inp : Input s src) : Input t rest :=
  ⟨adv.source.bytes, adv.source.text, adv.source.start, by rw [adv.cursor]; exact inp.stop,
    adv.pending.trans inp.pending, by rw [adv.sp]; exact inp.stack, by rw [adv.out]; exact inp.output⟩

/-- A prefix of blank rows may precede the row containing the name. -/
theorem Skip.Saved.handoff (saved : Skip.Saved t u name) (inp : Input s src) (adv : Stable s t)
    (suffix : Source t rest) (leftLine : s.regs R.p ≤ t.regs R.line)
    (cursor : t.regs R.p + rest.length = s.regs R.p + src.length) (span : Span t row) :
    Reference s u src name rest := by
  have mem : u.mem = Isa.upd s.mem (s.regs R.sp + 1) (t.regs R.p) := by
    rw [saved.mem, adv.mem, adv.sp]
  have slot : u.mem (s.regs R.sp + 1) = t.regs R.p := by rw [mem]; simp [Isa.upd]
  have gap : u.regs R.stop ≤ t.regs R.p := saved.stop ▸ span.bound
  have left : s.regs R.p < u.regs R.start := by
    exact Nat.lt_of_le_of_lt (Nat.le_trans leftLine span.start) saved.start
  refine ⟨adv.toFrame.trans saved.toFrame, saved.out.trans adv.out, ?_, Nat.le_of_lt left,
    saved.p, saved.len, saved.span, by rw [slot]; exact gap,
    by rw [slot]; exact Nat.le_of_eq cursor, ?_, suffix.bytes, ?_⟩
  · intro i ne
    rw [mem]; exact ite_eq_right ne
  · rw [slot, mem]
    have source := suffix.text
    rw [adv.mem] at source
    have := inp.stack.2
    have := suffix.start
    exact At_upd_out source (.inl (by omega))
  · have := saved.len
    omega

private theorem precede (adv : Advance s t src rest) (ref : Reference t u rest name more) :
    Reference s u src name more := by
  refine ⟨adv.toFrame.trans ref.toFrame, ref.out.trans adv.out, ?_,
    Nat.le_trans adv.mono ref.start, ref.p, ref.stop, ref.span, ?_, ?_, ?_, ref.bytes, ?_⟩
  · intro i ne
    rw [ref.same i (by rwa [adv.sp]), adv.mem]
  · rw [← adv.sp]; exact ref.gap
  · rw [← adv.sp, ← adv.cursor]; exact ref.resume
  · rw [← adv.sp]; exact ref.text
  · have := ref.cost
    have := adv.cursor
    have := adv.mono
    omega

private theorem parse_prepend {p : Parsed} {a : Cells} {refs : List Cells} {body : Cells} {bad}
    (eq : prepend a p = ⟨name :: refs, body, bad⟩) :
    a = name ∧ p = ⟨refs, body, bad⟩ := by
  cases p; simpa [prepend, and_assoc] using eq

/-- References are exposed even if a subsequent row is a bad import. -/
theorem reference {refs : List Cells} {body : Cells} {bad : Bool} (inp : Input s src)
    (parsed : parse src = ⟨name :: refs, body, bad⟩) :
    ∃ t rest, Run B.next_line s B.intern t ∧ Reference s t src name rest ∧
      parse rest = ⟨refs, body, bad⟩ := by
  induction src using (measure List.length).wf.induction generalizing s with
  | _ src ih =>
    have ne : src ≠ [] := by
      rintro rfl
      rw [parse_eq, remaining_nil] at parsed; cases parsed
    obtain ⟨row, rest, r⟩ := Row.get src
    obtain ⟨t, path, adv, span⟩ := scan inp.source ne r
    rw [parse_eq, r.remaining_eq] at parsed
    by_cases empty : text row = []
    · rw [ite_eq_left empty] at path parsed
      obtain ⟨u, more, tail, ref, suffix⟩ := ih rest (r.shorter ne) (adv.input inp) parsed
      exact ⟨u, more, path.trans tail, precede adv ref, suffix⟩
    rw [ite_eq_right empty] at path parsed
    split at parsed
    · rename_i kw
      split at parsed
      · rename_i valid
        have nonempty : arg (text row) ≠ [] := by
          intro no
          have id := valid.2
          rw [no] at id; contradiction
        obtain ⟨eq, suffix⟩ := parse_prepend parsed
        obtain ⟨u, enter, saved⟩ := Skip.enter (span empty) kw nonempty
          (adv.pending.trans inp.pending) (adv.input inp).stack.2
        have result := saved.handoff inp adv.toStable adv.source (Nat.le_of_eq adv.line.symm)
          adv.cursor (span empty)
        exact ⟨u, rest, path.trans enter, eq ▸ result, suffix⟩
      · cases parsed
    · have no := (remaining_bounds (({} : History).more row) rest).2
        (History.nonempty {} empty)
      rw [parsed] at no; contradiction

end FormLang.Stage2.ImportsGuest.Line
