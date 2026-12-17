import FormLang.Stage2.HostedDriverLogCore

/-! The slot-22 error continuation, from `fail` through the final branch to
`halt`. The selected reply at each command 3 is its unchanged port snapshot.
Neither a usable name nor a well-formed literal is needed to issue a command.
The separate physical packet proof must check those input spans. -/
namespace FormLang.Stage2.HostedDriver

/-- The 60/61 cases print a literal, space, the name selected by the proof
report and another space. A missing name still issues the third command. -/
def diagnosticPrefix (s : St) : List (Nat × Nat) :=
  if s.regs R.err = 60 ∨ s.regs R.err = 61 then
    let id := if s.regs R.err = 60 then 59 else 140
    [(s.mem (1000 + id), s.mem (2000 + id)), (3001, 1),
     (s.mem 12010, s.mem 12011), (3001, 1)]
  else []

/-- Ordered descriptors, in terms of the actual RAM at `fail`. -/
def diagnosticPairs (s : St) : List (Nat × Nat) :=
  diagnosticPrefix s ++ [(s.mem (1000 + s.regs R.err), s.mem (2000 + s.regs R.err)), (3000, 1)]

structure Diagnostic (s t : St) (es : List Event) : Prop where
  frame : LogFrame s.mem t.mem
  logs : LogOnly 3 s.mem es
  packets : es.map logPair = diagnosticPairs s

namespace Diagnostic
variable {s t : St} {es : List Event} (h : Diagnostic s t es)
include h

theorem status : t.mem 64 = s.mem 64 := h.frame.status

theorem during : ∀ e ∈ es, e.before 64 = s.mem 64 ∧ e.after 64 = s.mem 64 :=
  fun e hit => (h.logs e hit).status

theorem no_publish : ∀ e ∈ es, e.command ≠ 20 := h.logs.no_publish (by decide)

theorem replies : HostPort.Replies es := h.logs.replies

theorem length : es.length = if s.regs R.err = 60 ∨ s.regs R.err = 61 then 6 else 2 := by
  rw [← List.length_map (f := logPair), h.packets, diagnosticPairs, diagnosticPrefix]
  split <;> rfl

/-- Receipt errors never print a name or a prefix. The two command-3
descriptors are exactly the selected resource and the newline slot. -/
theorem receipt_pairs (err : (21 ≤ s.regs R.err ∧ s.regs R.err ≤ 32) ∨ s.regs R.err = 64) :
    es.map logPair = [(s.mem (1000 + s.regs R.err), s.mem (2000 + s.regs R.err)), (3000, 1)] := by
  rw [h.packets, diagnosticPairs, diagnosticPrefix, ite_eq_right (by omega), List.nil_append]

end Diagnostic

namespace Reporting

/-- Both the prefix and the final line read the table using a register.
The first argument store must not alias the second table lookup. -/
private theorem tableArgs (s : St) (r : Fin 20) (p : Code) (hi : s.regs r ≤ 140) :
    Run (.scalar (.store (.lit 9996) (.load (.bin (.lit 1000) .add (.reg r)))) ::
         .scalar (.store (.lit 9997) (.load (.bin (.lit 2000) .add (.reg r)))) :: p)
      s p (args s (s.mem (1000 + s.regs r)) (s.mem (2000 + s.regs r))) [] := by
  refine Run.slot (safe := ⟨⟨trivial, trivial, show 1000 + s.regs r < 2^64 by omega⟩,
    show 1000 + s.regs r < 33554432 by omega⟩) ?_
  refine Run.slot (safe := ⟨⟨trivial, trivial, show 2000 + s.regs r < 2^64 by omega⟩,
    show 2000 + s.regs r < 33554432 by omega⟩) ?_
  let a := s.mem (1000 + s.regs r)
  change Run p (args s a (Isa.upd s.mem 9996 a (2000 + s.regs r))) _ _ []
  rw [Isa.upd, ite_eq_right (show 2000 + s.regs r ≠ 9996 by omega)]
  exact Run.refl

private def sent (s : St) (a n : Nat) := store (args s a n) 9999 3

private theorem stderr {p q : Code} {s : St} {a n : Nat} {x : NamedScalar.Expr 20 true}
    (prep : Run p s (.scalar (.store (.lit 9999) x) :: q) (args s a n) [])
    (safe : HostPort.SafeExpr x (args s a n)) (three : x.eval (args s a n) = 3) :
    Trace 3 p s q (sent s a n) [event (args s a n) 3] :=
  (Trace.silent prep (args_frame s a n)).trans (issue safe three)

/-- No range extension or usage block follows these stop values. -/
private theorem finishLine (s : St) (stop : s.regs R.stop = s.regs R.err)
    (lo : 21 ≤ s.regs R.err) (hi : s.regs R.err ≤ 99) :
    Run B.after_508 s B.halt (setReg s R.err (s.regs R.err + 1)) [] := by
  refine Run.assign ⟨trivial, trivial, show s.regs R.err + 1 < 2^64 by omega⟩ ?_
  refine Run.no (decide_eq_false (show ¬ s.regs R.err + 1 ≤ s.regs R.stop by omega)) trivial trivial ?_
  refine Run.no (decide_eq_false (show s.regs R.stop ≠ 640 by omega)) trivial trivial ?_
  refine Run.no (decide_eq_false (show s.regs R.stop ≠ 626 by omega)) trivial trivial ?_
  refine Run.no (decide_eq_false (show s.regs R.stop ≠ 199 by omega)) trivial trivial ?_
  refine Run.no (decide_eq_false (show s.regs R.stop ≠ 167 by omega)) trivial trivial ?_
  exact Run.yes (l := .halt) (decide_eq_true (show s.regs R.stop ≠ 19 by omega)) trivial trivial Run.refl

private theorem singleLine (s : St) (log : s.regs R.log = 3)
    (lo : 21 ≤ s.regs R.err) (hi : s.regs R.err ≤ 99) :
    ∃ t es, Trace 3 B.single s B.halt t es ∧
      es.map logPair = [(s.mem (1000 + s.regs R.err), s.mem (2000 + s.regs R.err)), (3000, 1)] := by
  let a := setReg s R.stop (s.regs R.err)
  let b := sent a (s.mem (1000 + s.regs R.err)) (s.mem (2000 + s.regs R.err))
  let c := sent b 3000 1
  have start : Run B.single s B.line_out a [] := Run.assign trivial (Run.label Run.refl)
  have word : Run B.line_out a B.before_505
      (args a (s.mem (1000 + s.regs R.err)) (s.mem (2000 + s.regs R.err))) [] :=
    tableArgs a R.err _ (show s.regs R.err ≤ 140 by omega)
  have line : Run B.after_505 b B.before_508 (args b 3000 1) [] := Run.slot (Run.slot Run.refl)
  have first := stderr (q := B.after_505) (x := .reg R.log) word trivial log
  have last := stderr (q := B.after_508) (x := .reg R.log) line trivial log
  have printed := ((Trace.silent start (.refl _)).trans first).trans last
  exact ⟨_, _, printed.trans (Trace.silent (finishLine c rfl lo hi) (.refl _)), rfl⟩

private theorem nameArgs (s : St) :
    Run B.after_493 s B.before_496 (args s (s.mem 12010) (s.mem 12011)) [] :=
  Run.slot (safe := ⟨trivial, show 12010 < 33554432 by decide⟩)
    (Run.slot (safe := ⟨trivial, show 12011 < 33554432 by decide⟩) Run.refl)

/-- Both parts of the prefix append the same space packet. Hide the
intermediate stores when composing so no subsequent lookup must unfold them. -/
private theorem spaced {s : St} {p q : Code} {a n : Nat}
    (prep : Run p s (.scalar (.store (.lit 9999) (.lit 3)) ::
      .scalar (.store (.lit 9996) (.lit 3001)) :: .scalar (.store (.lit 9997) (.lit 1)) ::
      .scalar (.store (.lit 9999) (.lit 3)) :: q) (args s a n) []) :
    ∃ t es, Trace 3 p s q t es ∧ t.regs = s.regs ∧ es.map logPair = [(a, n), (3001, 1)] := by
  let u := sent s a n
  have space : Run (.scalar (.store (.lit 9996) (.lit 3001)) ::
      .scalar (.store (.lit 9997) (.lit 1)) :: .scalar (.store (.lit 9999) (.lit 3)) :: q)
      u (.scalar (.store (.lit 9999) (.lit 3)) :: q) (args u 3001 1) [] :=
    Run.slot (Run.slot Run.refl)
  have first := stderr prep trivial rfl
  exact ⟨_, _, first.trans (stderr space trivial rfl), rfl, rfl⟩

private theorem namedPrefix (s : St) (hi : s.regs R.id ≤ 140) :
    ∃ t es, Trace 3 B.prefix s B.single t es ∧ t.regs = s.regs ∧
      es.map logPair = [(s.mem (1000 + s.regs R.id), s.mem (2000 + s.regs R.id)), (3001, 1),
        (s.mem 12010, s.mem 12011), (3001, 1)] := by
  have word : Run B.prefix s B.before_490
      (args s (s.mem (1000 + s.regs R.id)) (s.mem (2000 + s.regs R.id))) [] :=
    tableArgs s R.id _ hi
  obtain ⟨u, front, start, saved, first⟩ := spaced (q := B.after_493) word
  obtain ⟨t, back, last, same, second⟩ := spaced (q := B.after_499) (nameArgs u)
  have next : Run B.after_499 t B.single t [] := Run.label Run.refl
  refine ⟨_, _, (start.trans last).trans (Trace.silent next (.refl _)), same.trans saved, ?_⟩
  rw [List.append_nil, List.map_append, first, second,
    start.frame 12010 (by unfold LogStable; decide), start.frame 12011 (by unfold LogStable; decide)]
  rfl

private theorem toSingle (s : St) :
    ∃ t es, Trace 3 B.fail s B.single t es ∧ t.regs R.log = 3 ∧ t.regs R.err = s.regs R.err ∧
      es.map logPair = diagnosticPrefix s := by
  let a := setReg s R.log 3
  by_cases named : s.regs R.err = 60 ∨ s.regs R.err = 61
  · let id := if s.regs R.err = 60 then 59 else 140
    let b := setReg a R.id id
    have pick : Run B.fail s B.prefix b [] := by
      refine Run.assign trivial ?_
      unfold b id
      split
      · rename_i yes
        exact Run.yes (l := .term_error) (decide_eq_true yes) trivial trivial
          (Run.assign trivial (Run.label Run.refl))
      · rename_i no
        exact Run.no (decide_eq_false no) trivial trivial
          (Run.no (decide_eq_false (not_not_intro (named.resolve_left no))) trivial trivial
            (Run.assign trivial (Run.jump (l := .prefix) Run.refl)))
    have hi : id ≤ 140 := by unfold id; split <;> decide
    obtain ⟨t, es, head, regs, pairs⟩ := namedPrefix b hi
    refine ⟨t, es, (Trace.silent pick (.refl _)).trans head, ?_, ?_, ?_⟩
    · rw [regs]; rfl
    · rw [regs]; rfl
    · rw [pairs, diagnosticPrefix, ite_eq_left named]; rfl
  · have start : Run B.fail s B.single a [] :=
      Run.assign trivial (Run.no (decide_eq_false (mt Or.inl named)) trivial trivial
        (Run.yes (l := .single) (decide_eq_true (mt Or.inr named)) trivial trivial Run.refl))
    exact ⟨_, _, Trace.silent start (.refl _), rfl, rfl, by rw [diagnosticPrefix, ite_eq_right named]; rfl⟩

end Reporting

/-- Actual checked control for the bounded error range, including empty,
invalid or unbounded packet descriptors. The `Run` is not a claim of Linux
service success. Word 64 is preserved, not initialized by this suffix. -/
theorem fail_diagnostic (s : St) (lo : 21 ≤ s.regs R.err) (hi : s.regs R.err ≤ 99) :
    ∃ t es, Run B.fail s B.halt t es ∧ Diagnostic s t es := by
  obtain ⟨u, front, head, log, err, pre⟩ := Reporting.toSingle s
  obtain ⟨t, back, tail, line⟩ := Reporting.singleLine u log (err.symm ▸ lo) (err.symm ▸ hi)
  have all := head.trans tail
  refine ⟨_, _, all.run, all.frame, all.logs, ?_⟩
  rw [List.map_append, pre, line, err, diagnosticPairs,
    head.frame (1000 + s.regs R.err) (by unfold LogStable; omega),
    head.frame (2000 + s.regs R.err) (by unfold LogStable; omega)]

/-- With returning print replies, every receipt error reaches `halt` after
just those two commands. This does not assume or establish payload bounds. -/
theorem fail_receipt_diagnostic (s : St)
    (err : (21 ≤ s.regs R.err ∧ s.regs R.err ≤ 32) ∨ s.regs R.err = 64) :
    ∃ t es, Run B.fail s B.halt t es ∧ Diagnostic s t es ∧
      es.map logPair = [(s.mem (1000 + s.regs R.err), s.mem (2000 + s.regs R.err)), (3000, 1)] := by
  obtain ⟨t, es, run, h⟩ := fail_diagnostic s (by omega) (by omega)
  exact ⟨t, es, run, h, h.receipt_pairs err⟩

end FormLang.Stage2.HostedDriver
