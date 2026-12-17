import FormLang.Stage2.HostedDriverDiagnostic

/-! Command safety does not depend on the returning snapshots selected by
`fail_diagnostic`. A finite prefix after `fail` can neither jump back to
publication nor change `log` after setting it to 3, even under arbitrary
host replies. This says nothing about such replies preserving RAM. -/
namespace FormLang.Stage2.HostedDriver

namespace DiagnosticControl
open NamedControl (Cmd labels label_mem)
open NamedScalar (Expr)

/-- End of the prefix includes the assignment to `log`. -/
private def earlier : Code :=
  B.entry.take Label.fail.index ++ [.label Label.fail.bytes, .scalar (.assign R.log (.lit 3))]

private theorem cut : B.entry = earlier ++ B.fail.tail := by
  rw [earlier, List.append_assoc]
  exact Label.fail.anchor

private def stderrValue : Expr 20 true → Bool
  | .lit k => decide (k.val = 3)
  | .reg i => decide (i = R.log)
  | _ => false

/-- All jumps stay in the suffix. All stores are to literal slots and any
port store takes its command either from `log` or from the literal 3. -/
private def allowed : Cmd 20 → Bool
  | .label _ => true
  | .jump x | .branch _ x => decide (x ∉ labels earlier)
  | .scalar (.assign i _) => decide (R.log ≠ i)
  | .scalar (.store (.lit k) v) => decide (k.val ≠ 9999) || stderrValue v
  | .scalar (.store _ _) => false

private theorem checked : B.fail.tail.all allowed = true := by decide +kernel

variable {p q : Code} {s t : St} {es : List Event}

private theorem target {x : NamedParse.Bytes} {pre : Code}
    (defn : B.entry = pre ++ .label x :: q) (away : x ∉ labels earlier) :
    q.all allowed = true := by
  have ok := checked
  rcases List.append_eq_append_iff.mp (cut.symm.trans defn) with ⟨_, _, tail⟩ | ⟨more, old, tail⟩
  · rw [tail, List.all_append, Bool.and_eq_true, List.all_cons, Bool.and_eq_true] at ok
    exact ok.2.2
  · cases more with
    | nil =>
      rw [List.nil_append] at tail
      rw [← tail, List.all_cons, Bool.and_eq_true] at ok
      exact ok.2
    | cons c cs =>
      have eq := (List.cons.inj tail).1
      subst c
      apply False.elim
      apply away
      rw [old]
      exact label_mem.mpr (List.mem_append_right _ (.head _))

private theorem port {a v : Expr 20 true} (log : s.regs R.log = 3)
    (ok : allowed (.scalar (.store a v)) = true) (hit : a.eval s = 9999) : v.eval s = 3 := by
  cases a <;> try contradiction
  rename_i k
  change k.val = 9999 at hit
  rw [allowed, hit, decide_eq_false (not_not_intro rfl), Bool.false_or] at ok
  cases v with
  | reg i =>
    have eq : i = R.log := of_decide_eq_true ok
    subst i
    exact log
  | lit k => exact of_decide_eq_true ok
  | _ => contradiction

private theorem step (one : HostPort.Step B.entry p s q t es)
    (ok : p.all allowed = true) (log : s.regs R.log = 3) :
    q.all allowed = true ∧ t.regs R.log = 3 ∧ ∀ e ∈ es, e.command = 3 := by
  cases one <;> rw [List.all_cons, Bool.and_eq_true] at ok
  case assign =>
    rw [allowed] at ok
    have off := of_decide_eq_true ok.1
    exact ⟨ok.2, (ite_eq_right off).trans log, fun _ hit => nomatch hit⟩
  case store | label | no => exact ⟨ok.2, log, fun _ hit => nomatch hit⟩
  case port hit =>
    refine ⟨ok.2, log, ?_⟩
    intro e mem
    cases List.mem_singleton.mp mem
    exact port log ok.1 hit
  case jump | yes =>
    rw [allowed] at ok
    exact ⟨target (by assumption) (of_decide_eq_true ok.1), log, fun _ hit => nomatch hit⟩

private theorem path (h : Run p s q t es) (ok : p.all allowed = true) (log : s.regs R.log = 3) :
    ∀ e ∈ es, e.command = 3 := by
  induction h with
  | refl => exact fun _ hit => nomatch hit
  | step one _ _ ih =>
    obtain ⟨next, saved, here⟩ := step one ok log
    intro e hit
    exact (List.mem_append.mp hit).elim (here e) (ih next saved e)

end DiagnosticControl

/-- Any checked prefix, even if a malformed packet prevents resumption.
Unlike the exact returning trace, this requires no bound even on `err`. -/
theorem fail_stderr {s t : St} {q : Code} {es : List Event} (path : Run B.fail s q t es) :
    ∀ e ∈ es, e.command = 3 := by
  cases path with
  | refl => exact fun _ hit => nomatch hit
  | step one _ more =>
    cases one
    exact DiagnosticControl.path more DiagnosticControl.checked rfl

theorem fail_no_publish {s t : St} {q : Code} {es : List Event} (path : Run B.fail s q t es) :
    ∀ e ∈ es, e.command ≠ 20 := by
  intro e hit
  rw [fail_stderr path e hit]
  decide

end FormLang.Stage2.HostedDriver
