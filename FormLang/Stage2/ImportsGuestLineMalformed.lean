import FormLang.Stage2.ImportsGuestLineReference
import FormLang.Stage2.ImportsGuestLineFinish

/-!
# The first invalid import after a valid prefix

The guest rejects a late import or an empty argument at the line scanner.
A nonempty but invalid argument instead reaches `intern`: rejection of
that spelling belongs to the name loop, not to the line scanner.
-/
namespace FormLang.Stage2.ImportsGuest.Line
open ProofJobs ProofImports SelfHost SelfHost.Stage1

variable {s t : St} {src body row name rest : Cells}

/-- Reading any reference before the saved resume stays in the original
source bytes, including in the non-identifier case. -/
theorem Reference.name_bytes (ref : Reference s t src name rest) (inp : Input s src) :
    Bytes name := by
  intro c hc
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hc
  have lower := ref.start
  have endName := ref.stop
  have gap := ref.gap
  have resume := ref.resume
  have srcLow := inp.start
  have slot := inp.stack.2
  let j := t.regs R.start + i - s.regs R.p
  have hj : j < src.length := by unfold j; omega
  have ptr : s.regs R.p + j = t.regs R.start + i := by unfold j; omega
  have atSrc := (At_append.mp inp.text).1 j hj
  rw [ptr] at atSrc
  rw [← ref.span i hi, ref.same _ (by omega), atSrc]
  exact inp.bytes _ (List.getElem_mem ..)

/-- Since `text` is right-trimmed, a missing argument also means that no
space remains within the span after the key. -/
private theorem empty_arg (span : Span t row) (emp : arg (text row) = []) :
    t.regs R.split = t.regs R.stop := by
  have parts := words_split (text row)
  rw [emp, List.append_nil] at parts
  cases e : (gap (text row)).reverse with
  | nil =>
    have g : gap (text row) = [] := List.reverse_eq_nil_iff.mp e
    rw [g, List.append_nil] at parts
    rw [span.split, span.stop, parts]
  | cons c cs =>
    have g := congrArg List.reverse e
    rw [List.reverse_reverse, List.reverse_cons] at g
    have w := gap_white (text row) c (by rw [g]; simp)
    rw [g, ← List.append_assoc] at parts
    rw [text_last parts.symm] at w
    contradiction

private theorem reject (span : Span t row) (kw : key (text row) = ProofSource.ascii "import")
    (bad : t.regs R.pending ≠ 0 ∨ arg (text row) = []) :
    Run B.keyword t B.bad_import (setReg t R.kind 1) := by
  refine (Keyword.reference span kw).trans ?_
  by_cases pending : t.regs R.pending = 0
  · have no := empty_arg span (bad.resolve_left (not_not_intro pending))
    exact Run.no (decide_eq_false (not_not_intro pending))
      (Run.yes (l := .bad_import) (decide_eq_true no) Run.refl)
  · exact Run.yes (l := .bad_import) (decide_eq_true pending) Run.refl

/-- Either the scanner itself detects the error, or a nonempty argument
is handed to the name checker with its precise invalid spelling. -/
theorem malformed (inp : Input s src) (parsed : parse src = ⟨[], body, true⟩)
    (cap : s.regs R.out + body.length + 1 ≤ 1850000) :
    (∃ t, Run B.next_line s B.bad_import t ∧ t.mem 524287 = s.mem 524287 ∧ Frame s t) ∨
    (∃ t name rest, Run B.next_line s B.intern t ∧ Reference s t src name rest ∧
      name ≠ [] ∧ identifier name = false ∧ Bytes name) := by
  obtain ⟨t, path, h, rest, row, prog, _, span, left, kw, invalid⟩ :=
    invalid_keyword inp parsed cap
  by_cases bad : t.regs R.pending ≠ 0 ∨ arg (text row) = []
  · have f : Frame t (setReg t R.kind 1) := ⟨rfl,rfl,rfl,rfl,rfl⟩
    have low := inp.output.1
    exact .inl ⟨_, path.trans (reject span kw bad), prog.same 524287 (.inl (by omega)),
      prog.toFrame.trans f⟩
  · have zero : t.regs R.pending = 0 := Decidable.of_not_not (not_or.mp bad).1
    have ne := (not_or.mp bad).2
    have emp := prog.flags.empty.mp zero
    have wrong : identifier (arg (text row)) = false := by
      cases e : identifier (arg (text row))
      · rfl
      · exact (invalid ⟨emp, e⟩).elim
    have out : t.regs R.out = s.regs R.out := by simp [prog.out, emp, written]
    have st : Stable s t := ⟨prog.toFrame, funext (fun i => prog.same i (by omega)), out,
      zero.trans inp.pending.symm⟩
    obtain ⟨u, enter, saved⟩ := Skip.enter span kw ne zero (by rw [prog.sp]; exact inp.stack.2)
    have ref := saved.handoff inp st prog.source left prog.cursor span
    exact .inr ⟨u, _, rest, path.trans enter, ref, ne, wrong, ref.name_bytes inp⟩

end FormLang.Stage2.ImportsGuest.Line
