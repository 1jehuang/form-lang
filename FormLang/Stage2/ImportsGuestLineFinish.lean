import FormLang.Stage2.ImportsGuestLineLocal

/-!
# Iterating local rows

`Progress` connects the parser's forward history to the entire output
segment written since this invocation. Thus even a bound only on the final
body suffices for every intermediate copy. On malformed input this loop
stops at the offending keyword, before the guest takes its error branch.
-/
namespace FormLang.Stage2.ImportsGuest.Line
open ProofJobs ProofImports SelfHost SelfHost.Stage1

variable {base s t : St} {orig src rest row body : Cells} {h : History} {bad : Bool}

structure Progress (base s : St) (orig src : Cells) (h : History) : Prop
    extends Wrote base s (written (base.regs R.sp) (base.regs R.out) h.body) where
  source : Source s src
  flags : Flags s h
  mono : base.regs R.p ≤ s.regs R.p
  cursor : s.regs R.p + src.length = base.regs R.p + orig.length

namespace Progress

private theorem init (inp : Input s src) : Progress s s src src {} := by
  have st : Stable s s := ⟨⟨rfl,rfl,rfl,rfl,rfl⟩,rfl,rfl,rfl⟩
  exact ⟨Wrote.empty st, inp.source, ⟨by simp [inp.pending], by simp [inp.pending]⟩,
    Nat.le_refl _, rfl⟩

private theorem scan (prog : Progress base s orig src h) (adv : Advance s t src rest) :
    Progress base t orig rest h :=
  ⟨by simpa using prog.toWrote.append (Wrote.empty adv.toStable), adv.source,
    prog.flags.keep adv.toStable, Nat.le_trans prog.mono adv.mono, adv.cursor.trans prog.cursor⟩

private theorem written_eq {sp out : Nat} (ne : body ≠ []) :
    written sp out body = initial sp out ++ body := by
  rw [written, ite_eq_right ne, initial]
  split
  · rfl
  · split <;> rfl

private theorem size (sp out : Nat) (body : Cells) : (written sp out body).length ≤ body.length + 1 := by
  unfold written
  split
  · simp
  · split
    · simp
    · split <;> simp

private theorem append (prog : Progress base s orig src h) (ne : text row ≠ []) :
    written (base.regs R.sp) (base.regs R.out) (h.more row).body =
      written (base.regs R.sp) (base.regs R.out) h.body ++ chunk s h row := by
  rw [written_eq (h.nonempty ne)]
  by_cases emp : h.body = []
  · have out : s.regs R.out = base.regs R.out := by simp [prog.out, emp, written]
    simp [History.more, chunk, separator, emp, written, prog.sp, out]
  · rw [written_eq emp]
    simp [History.more, chunk, separator, emp]

private theorem room (prog : Progress base s orig src h) (ne : text row ≠ [])
    (parsed : remaining (h.more row) src = ⟨[], body, bad⟩)
    (cap : base.regs R.out + body.length + 1 ≤ 1850000) :
    s.regs R.out + (chunk s h row).length ≤ 1850000 := by
  have len := (remaining_bounds (h.more row) src).1
  rw [parsed] at len
  change (h.more row).body.length ≤ body.length at len
  rw [prog.out, Nat.add_assoc, ← List.length_append, ← prog.append ne]
  have := size (base.regs R.sp) (base.regs R.out) (h.more row).body
  omega

private theorem emit (prog : Progress base s orig src h) (ne : text row ≠ [])
    (span : Span s row) (ordinary : key (text row) ≠ ProofSource.ascii "import")
    (parsed : remaining (h.more row) src = ⟨[], body, bad⟩)
    (cap : base.regs R.out + body.length + 1 ≤ 1850000) :
    ∃ t, Run B.keyword s B.next_line t ∧ Progress base t orig src (h.more row) := by
  have space := prog.room ne parsed cap
  obtain ⟨t, run, w, p, flags⟩ := Local.run span ne prog.flags ordinary space
  have safe : t.regs R.out ≤ s.regs R.p := by
    rw [w.out]; exact Nat.le_trans space (Nat.le_trans (by decide) prog.source.start)
  refine ⟨t, run, ?_, ⟨prog.source.bytes, ?_, by rw [p]; exact prog.source.start⟩, flags,
    by rw [p]; exact prog.mono, by rw [p]; exact prog.cursor⟩
  · rw [prog.append ne]; exact prog.toWrote.append w
  · rw [p]; exact w.keep prog.source.text safe

private theorem done (prog : Progress base s orig src h) : Locals base s h.body :=
  ⟨prog.toFrame, prog.flags.empty, prog.out, prog.text, prog.same⟩

end Progress

def Invalid (base s : St) (orig body : Cells) : Prop :=
  ∃ h rest row, Progress base s orig rest h ∧ h.body = body ∧ Span s row ∧
    base.regs R.p ≤ s.regs R.line ∧ key (text row) = ProofSource.ascii "import" ∧
    ¬ (h.body = [] ∧ identifier (arg (text row)) = true)

private theorem loop (prog : Progress base s orig src h)
    (parsed : remaining h src = ⟨[], body, bad⟩)
    (cap : base.regs R.out + body.length + 1 ≤ 1850000) :
    ∃ t, Run B.next_line s (if bad then B.keyword else B.done) t ∧
      (if bad then Invalid base t orig body else Locals base t body) := by
  induction src using (measure List.length).wf.induction generalizing s h with
  | _ src ih =>
    by_cases empty : src = []
    · subst src
      rw [remaining_nil] at parsed
      cases parsed
      exact ⟨s, prog.source.done, prog.done⟩
    obtain ⟨row, rest, r⟩ := Row.get src
    obtain ⟨t, path, adv, span⟩ := scan prog.source empty r
    have next := prog.scan adv
    have shorter := r.shorter empty
    rw [r.remaining_eq] at parsed
    by_cases blank : text row = []
    · rw [ite_eq_left blank] at path parsed
      obtain ⟨u, tail, result⟩ := ih rest shorter next parsed
      exact ⟨u, path.trans tail, result⟩
    rw [ite_eq_right blank] at path parsed
    split at parsed
    · rename_i kw
      split at parsed
      · cases parsed
      · rename_i invalid
        cases parsed
        exact ⟨t, path, h, rest, row, next, rfl, span blank,
          by rw [adv.line]; exact prog.mono, kw, invalid⟩
    · rename_i ordinary
      obtain ⟨a, localPath, emitted⟩ := next.emit blank (span blank) ordinary parsed cap
      obtain ⟨u, tail, result⟩ := ih rest shorter emitted parsed
      exact ⟨u, path.trans (localPath.trans tail), result⟩

theorem locals (inp : Input s src) (parsed : parse src = ⟨[], body, false⟩)
    (cap : s.regs R.out + body.length + 1 ≤ 1850000) :
    ∃ t, Run B.next_line s B.done t ∧ Locals s t body :=
  loop (bad := false) (Progress.init inp) parsed cap

theorem invalid_keyword (inp : Input s src) (parsed : parse src = ⟨[], body, true⟩)
    (cap : s.regs R.out + body.length + 1 ≤ 1850000) :
    ∃ t, Run B.next_line s B.keyword t ∧ Invalid s t src body :=
  loop (bad := true) (Progress.init inp) parsed cap

end FormLang.Stage2.ImportsGuest.Line
