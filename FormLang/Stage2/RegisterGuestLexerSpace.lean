import FormLang.Stage2.RegisterGuestLexerAtom

/-! Suppress leading whitespace and empty lines, emit LF on every populated
line including CRLF, and reject control bytes outside the permitted range.
The keyword prelude also uses the `cursor != start` branch of `whitespace`. -/
namespace FormLang.Stage2.RegisterGuest.Lexer
open NamedParse

structure Flags (dirty g : Bool) (s : St) : Prop where
  line : Line dirty s
  gap : s.regs R.gap = g.toNat
  clean : dirty = false → g = false

variable {Inv : Invariant} {d e : Dict} {s t : St} {n c : Nat} {dirty g : Bool}

theorem Flags.token {w} (h : Flags dirty g s) (emit : Atom Inv d e s t n w) : Flags true false t := by
  refine ⟨?_,emit.gap,by simp⟩
  have line := h.line
  change t.regs R.start < t.regs R.cursor
  rw [emit.start,emit.cursor,List.length_singleton]
  unfold Line at line; split at line <;> omega

def fresh (s : St) (c : Nat) := setReg (setReg s R.link 5050) R.ch c

theorem Flags.fresh (h : Flags dirty g s) (c : Nat) : Flags dirty g (Lexer.fresh s c) := by
  refine ⟨?_,h.gap,h.clean⟩
  unfold Line
  exact h.line

theorem end_path (zero : s.mem (s.regs R.p) = 0) : Run B.scan s B.end_text (fresh s 0) :=
  (Classify.punctuation zero (by unfold Part Initial Digit; omega)).trans
    (Run.yes (l := .end_text) rfl Run.refl)

theorem line_path (read : s.mem (s.regs R.p) = c) (br : c = 10 ∨ c = 13) :
    Run B.scan s B.line_feed (fresh s c) := by
  refine (Classify.punctuation read (by unfold Part Initial Digit; omega)).trans ?_
  refine Run.no (decide_eq_false (show c ≠ 0 by omega)) ?_
  refine Run.no (decide_eq_false (show c ≠ 35 by omega)) ?_
  rcases br with rfl | rfl
  · exact Run.yes (l := .line_feed) rfl Run.refl
  · exact Run.no rfl (Run.yes (l := .line_feed) rfl Run.refl)

private theorem low_path (read : s.mem (s.regs R.p) = c) (nz : 0 < c) (small : c ≤ 32)
    (other : Nonbreak c) : Run B.scan s (B.punctuation.drop 5) (fresh s c) := by
  refine (Classify.punctuation read (by unfold Part Initial Digit; omega)).trans ?_
  refine Run.no (decide_eq_false (Nat.ne_of_gt nz)) ?_
  refine Run.no (decide_eq_false (show c ≠ 35 by omega)) ?_
  exact Run.no (decide_eq_false other.1) (Run.no (decide_eq_false other.2)
    (Run.no (decide_eq_false (Nat.not_lt.mpr small)) Run.refl))

theorem control_reject (read : s.mem (s.regs R.p) = c) (nz : 0 < c)
    (bad : c < 9 ∨ 13 < c ∧ c < 32) : ∃ t, Run B.scan s B.halt t ∧ t.mem = s.mem := by
  refine ⟨fresh s c,(low_path read nz (by omega) ⟨by omega,by omega⟩).trans ?_,rfl⟩
  refine Run.no (decide_eq_false (show c ≠ 32 by omega)) ?_
  rcases bad with lo | hi
  · exact Run.yes (l := .halt) (decide_eq_true lo) Run.refl
  · exact Run.no (decide_eq_false (show ¬c < 9 by omega))
      (Run.yes (l := .halt) (decide_eq_true hi.1) Run.refl)

private theorem space_path (read : s.mem (s.regs R.p) = c) (space : Space c) :
    Run B.scan s B.whitespace (fresh s c) := by
  unfold Space at space
  refine (low_path read (by omega) (by omega) ⟨by omega,by omega⟩).trans ?_
  by_cases blank : c = 32
  · exact Run.yes (l := .whitespace) (decide_eq_true blank) Run.refl
  exact Run.no (decide_eq_false blank) (Run.no (decide_eq_false (show ¬c < 9 by omega))
    (Run.no (decide_eq_false (show ¬c > 13 by omega)) (Run.label Run.refl)))

private theorem skip_path (s : St) : Run B.skip s B.scan (bump s) :=
  Run.assign (Run.jump (l := .scan) Run.refl)

theorem space_after (read : s.mem (s.regs R.p) = c) (sp : Space c)
    (ne : s.regs R.cursor ≠ s.regs R.start) :
    Run B.scan s B.scan (bump (setReg (fresh s c) R.gap 1)) :=
  (space_path read sp).trans (Run.no (decide_eq_false ne) (Run.assign (Run.label (skip_path _))))

theorem space (inv : Inv d (s.regs R.heap) s.mem) (h : Flags dirty g s)
    (read : s.mem (s.regs R.p) = c) (sp : Space c) (floor : 5050 < s.regs R.cursor) :
    ∃ t, Run B.scan s B.scan t ∧ Inv d (t.regs R.heap) t.mem ∧ Segment d d s t 1 [] ∧
      Flags dirty dirty t := by
  cases dirty with
  | false =>
    have eq : s.regs R.cursor = s.regs R.start := Eq.symm h.line
    have gap : s.regs R.gap = 0 := h.gap.trans (congrArg Bool.toNat (h.clean rfl))
    exact ⟨bump (fresh s c),(space_path read sp).trans
      (Run.yes (l := .skip) (decide_eq_true eq) (skip_path _)),inv,
      Segment.idle floor rfl rfl rfl rfl,h.line,gap,fun _ => rfl⟩
  | true =>
    exact ⟨_,space_after read sp (Nat.ne_of_gt h.line),inv,
      Segment.idle floor rfl rfl rfl rfl,h.line,rfl,by simp⟩

private def breakState (s : St) :=
  setReg (setReg (setReg s R.start (s.regs R.cursor + 3)) R.gap 0) R.ch 10

theorem line_feed (trie : TrieCut Inv) (inv : Inv d (s.regs R.heap) s.mem)
    (h : Flags dirty g s) (floor : 5050 < s.regs R.cursor) (room : s.regs R.cursor + 3 ≤ 2000000) :
    ∃ t, Run B.line_feed s B.scan t ∧ Inv d (t.regs R.heap) t.mem ∧
      Segment d d s t 1 (if dirty then [lf] else []) ∧ Flags false false t := by
  cases dirty with
  | false =>
    have gap : s.regs R.gap = 0 := h.gap.trans (congrArg Bool.toNat (h.clean rfl))
    have eq : s.regs R.cursor = s.regs R.start := Eq.symm h.line
    exact ⟨bump s,Run.yes (l := .skip) (decide_eq_true eq) (skip_path _),inv,
      Segment.idle floor rfl rfl rfl rfl,h.line,gap,fun _ => rfl⟩
  | true =>
    have ne : s.regs R.cursor ≠ s.regs R.start := Nat.ne_of_gt h.line
    let a := bump (breakState s)
    refine ⟨put a d .eol,?_,put_inv (s := a) trie _ inv floor room,?_,rfl,rfl,fun _ => rfl⟩
    · exact Run.no (decide_eq_false ne) (Run.assign (Run.assign (Run.assign
        (Run.label (symbol_token (breakState s) d)))))
    · exact put_segment (t := a) (tok := .eol) (g := false) floor (by decide) trivial (.refl _)
        (fun _ _ _ => rfl) rfl rfl (Nat.le_add_right _ _) rfl

end FormLang.Stage2.RegisterGuest.Lexer
