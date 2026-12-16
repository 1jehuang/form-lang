import FormLang.Stage2.LogicParserGuestMove

/-! The ordered tests starting at `lex`, together with the corresponding
one-byte and two-byte transitions. The scalar code tests LF and the input
bound before space or punctuation, and NUL even before the equality test. -/
namespace FormLang.Stage2.LogicParserGuest
open LogicSource (Bytes space initial digit punctuation)

variable {s t : St} {a b : Names} {c n : Nat} {xs : List Raw}

inductive Choice (c : Nat) : Label → Prop where
  | space : LogicSource.space c = true → Choice c .space
  | invalid : (c < 9 ∨ 127 < c) → Choice c .halt
  | arrow : c = 45 → Choice c .arrow
  | name : initial c = true → Choice c .identifier
  | number : digit c = true → Choice c .numeral
  | mark : initial c = false → digit c = false → c ≠ 45 → 14 ≤ c → c < 128 → c ≠ 32 → Choice c .punctuation

private def Routed (s : St) (p : Cursor) :=
  ∃ target, Choice (s.regs R.ch) target ∧ Run p s target.cursor s

private theorem Routed.no {p : Cursor} {e : NamedControl.Test 23} {x : Bytes}
    (miss : e.holds s = false) (more : Routed s p) : Routed s (.branch e x :: p) := by
  obtain ⟨l,choice,run⟩ := more; exact ⟨l,choice,.no miss run⟩

private theorem Routed.yes {p : Cursor} {e : NamedControl.Test 23} {l : Label}
    (hit : e.holds s = true) (choice : Choice (s.regs R.ch) l) :
    Routed s (.branch e l.bytes :: p) := ⟨l,choice,.yes hit .refl⟩

private theorem tests (s : St) (notLF : s.regs R.ch ≠ 10) : Routed s (B.lex.drop 5) := by
  by_cases blank : s.regs R.ch = 32
  · exact .yes (decide_eq_true blank) (.space (by rw [blank]; rfl))
  refine .no (decide_eq_false blank) ?_
  by_cases low : s.regs R.ch < 9
  · exact .yes (decide_eq_true low) (.invalid (.inl low))
  refine .no (decide_eq_false low) ?_
  by_cases ws : s.regs R.ch ≤ 13
  · exact .yes (decide_eq_true ws) (.space (by simp [space]; omega))
  refine .no (decide_eq_false ws) ?_
  by_cases high : s.regs R.ch > 127
  · exact .yes (decide_eq_true high) (.invalid (.inr high))
  refine .no (decide_eq_false high) ?_
  by_cases arrow : s.regs R.ch = 45
  · exact .yes (decide_eq_true arrow) (.arrow arrow)
  refine .no (decide_eq_false arrow) ?_
  by_cases under : s.regs R.ch = 95
  · exact .yes (decide_eq_true under) (.name (by rw [under]; rfl))
  refine .no (decide_eq_false under) ?_
  have mark (other : s.regs R.ch < 48 ∨ (57 < s.regs R.ch ∧ s.regs R.ch < 65) ∨
      (90 < s.regs R.ch ∧ s.regs R.ch < 97) ∨ 122 < s.regs R.ch) :
      Choice (s.regs R.ch) .punctuation :=
    .mark (by simp [initial]; omega) (by simp [digit]; omega) arrow (by omega) (by omega) blank
  by_cases small : s.regs R.ch < 48
  · exact .yes (decide_eq_true small) (mark (.inl small))
  refine .no (decide_eq_false small) ?_
  by_cases num : s.regs R.ch ≤ 57
  · exact .yes (decide_eq_true num) (.number (by simp [digit]; omega))
  refine .no (decide_eq_false num) ?_
  by_cases next : s.regs R.ch < 65
  · exact .yes (decide_eq_true next) (mark (by omega))
  refine .no (decide_eq_false next) ?_
  by_cases cap : s.regs R.ch ≤ 90
  · exact .yes (decide_eq_true cap) (.name (by simp [initial]; omega))
  refine .no (decide_eq_false cap) ?_
  by_cases gap : s.regs R.ch < 97
  · exact .yes (decide_eq_true gap) (mark (by omega))
  refine .no (decide_eq_false gap) ?_
  by_cases last : s.regs R.ch ≤ 122
  · exact .yes (decide_eq_true last) (.name (by simp [initial]; omega))
  exact .no (decide_eq_false last) ⟨_,mark (by omega),.label .refl⟩

def fetched (s : St) := setReg s R.ch (s.mem (s.regs R.pc))

theorem dispatch (le : s.regs R.pc < 786432) (read : s.mem (s.regs R.pc) = c)
    (nz : c ≠ 0) (notLF : c ≠ 10) :
    ∃ l, Choice c l ∧ Run B.lex s l.cursor (fetched s) := by
  have ch : (fetched s).regs R.ch = c := read
  have nonzero : s.mem (s.regs R.pc) ≠ 0 := by rwa [read]
  have more : ¬s.regs R.pc > 786432 := by omega
  have data : (fetched s).regs R.ch ≠ 10 := by rwa [ch]
  obtain ⟨l,choice,run⟩ := tests (fetched s) data
  rw [ch] at choice
  exact ⟨l,choice,.no (decide_eq_false more) (.assign (.no (decide_eq_false nonzero)
    (.no (decide_eq_false (Nat.ne_of_lt le)) (.no (decide_eq_false data) run))))⟩

theorem Ready.fetched (r : Ready s a) : Ready (LogicParserGuest.fetched s) a :=
  ⟨r.pool,r.pc,r.tok,r.count,r.space,r.status⟩

theorem Moved.fetched (d : Moved (LogicParserGuest.fetched s) t a b n xs) : Moved s t a b n xs :=
  ⟨d.ready,d.pc,d.tok,d.size,d.frame,d.ext,d.valid,d.out⟩

theorem symbol_word (a : Names) (lo : 14 ≤ c) (hi : c < 128) (ne : c ≠ 45) :
    (symbol c).word a = c ∧ (symbol c).Valid a := by
  unfold symbol
  cases eq : punctuation c with
  | none => exact ⟨rfl,by omega,hi,ne,eq⟩
  | some t => unfold punctuation at eq; split at eq <;> cases eq <;> exact ⟨rfl,trivial⟩

private def movePC (s : St) := setReg s R.pc (s.regs R.pc + 1)

def writePunctuation (s : St) :=
  movePC (setReg (store s (s.regs R.tok) (s.regs R.ch)) R.tok (s.regs R.tok + 1))

theorem punctuate (s : St) : Run B.punctuation s B.lex (writePunctuation s) :=
  .store (.assign (.label (.assign (.jump .refl))))

theorem whitespace (r : Ready s a) : ∃ t, Run B.space s B.lex t ∧ Moved s t a a 1 [] :=
  ⟨movePC s,.assign (.jump .refl),r.skip rfl rfl rfl rfl⟩

theorem punctuation_run (r : Ready s a) (le : s.regs R.pc ≤ 786432) (ch : s.regs R.ch = c)
    (lo : 14 ≤ c) (hi : c < 128) (ne : c ≠ 45) :
    ∃ t, Run B.punctuation s B.lex t ∧ Moved s t a a 1 [symbol c] := by
  obtain ⟨f,pool⟩ := r.pool
  obtain ⟨word,valid⟩ := symbol_word a lo hi ne
  refine ⟨_,punctuate s,r.emit le (by decide) rfl rfl ?_ pool Below.refl ?_ Extends.refl valid⟩
  · change s.regs R.heap ≤ s.regs R.heap + 5 * 1; omega
  · rw [word,← ch]; rfl

theorem arrow_run (r : Ready s a) (le : s.regs R.pc ≤ 786432) (ch : s.regs R.ch = 45)
    (next : s.mem (s.regs R.pc + 1) = 62) :
    ∃ t, Run B.arrow s B.lex t ∧ Moved s t a a 2 [.good .arrow] := by
  obtain ⟨f,pool⟩ := r.pool
  refine ⟨_,.no (decide_eq_false (Decidable.not_not.mpr next))
    (.assign (.jump (punctuate (movePC s)))),r.emit le (by decide) rfl rfl ?_ pool Below.refl ?_
      Extends.refl trivial⟩
  · change s.regs R.heap ≤ s.regs R.heap + 5 * 2; omega
  · change Isa.upd s.mem (s.regs R.tok) (s.regs R.ch) = _; rw [ch]; rfl

theorem bad_arrow (r : Ready s a) (ne : s.mem (s.regs R.pc + 1) ≠ 62) : Failed B.arrow s :=
  ⟨s,.yes (decide_eq_true ne) .refl,by rw [r.status.1]; decide,r.status.2⟩

theorem dispatch_lf (le : s.regs R.pc < 786432) (read : s.mem (s.regs R.pc) = 10) :
    Run B.lex s B.separator (fetched s) := by
  have nz : s.mem (s.regs R.pc) ≠ 0 := by omega
  have more : ¬s.regs R.pc > 786432 := by omega
  exact .no (decide_eq_false more) (.assign (.no (decide_eq_false nz)
    (.no (decide_eq_false (Nat.ne_of_lt le)) (.yes (decide_eq_true read) .refl))))

theorem dispatch_nul (le : s.regs R.pc ≤ 786432) (read : s.mem (s.regs R.pc) = 0) :
    Run B.lex s B.end_text (fetched s) :=
  .no (decide_eq_false (Nat.not_lt.mpr le)) (.assign (.yes (decide_eq_true read) .refl))

end FormLang.Stage2.LogicParserGuest
