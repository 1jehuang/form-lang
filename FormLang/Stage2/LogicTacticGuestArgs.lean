import FormLang.Stage2.LogicTacticGuestRoute

/-!
# Slot 12: argument and eigenvariable actions

The range tests below are precisely the guest tests, even for words that a
five-digit lexer will never emit. The decoder proves tighter bounds later.
-/
namespace FormLang.Stage2.LogicParserGuest.Tactics

variable {s t : St} {p q : Cursor}

theorem noReject (pass : ¬Rejected p s) (path : Run p s q t) : ¬Rejected q t :=
  fun bad => pass (bad.before path)

private theorem bad_index (pending : Pending s) : Rejected B.bad_index s :=
  ⟨store s 524286 4, .store (.jump .refl), by change 4 ≠ 0; decide, pending.2⟩

private theorem duplicate (pending : Pending s) : Rejected B.duplicate s :=
  ⟨store s 524286 3, .store (.jump .refl), by change 3 ≠ 0; decide, pending.2⟩

private theorem bad_argument (pending : Pending s) : Rejected B.bad_argument s := by
  by_cases h : s.regs R.tag = 7
  · exact (bad_index pending).before (.no (decide_eq_false (fun ne => ne h)) (.label .refl))
  · exact .stop pending (.yes (decide_eq_true h) .refl)

abbrev clearArgs (s : St) := setReg (setReg s R.a 0) R.b 0
abbrev readA (s : St) := shift (setReg (clearArgs s) R.a (word s - 128))
abbrev readB (s : St) := shift (setReg s R.b (word s - 128))
abbrev afterA := B.arguments.drop 8
abbrev Number (v : Nat) := 128 ≤ v ∧ v < 3000000
abbrev TakesA (s : St) := 2 ≤ s.regs R.tag ∧ s.regs R.tag ≠ 6

theorem simple_run (low : s.regs R.tag < 2) :
    Run B.arguments s B.emit_step (clearArgs s) :=
  .assign (.assign (.yes (decide_eq_true low) .refl))

theorem generalize_run (six : s.regs R.tag = 6) :
    Run B.arguments s B.index_argument (clearArgs s) :=
  .assign (.assign (.no (decide_eq_false (show ¬s.regs R.tag < 2 by omega))
    (.yes (decide_eq_true six) .refl)))

theorem readA_run (op : TakesA s) (num : Number (word s)) :
    Run B.arguments s afterA (readA s) :=
  .assign (.assign (.no (decide_eq_false (Nat.not_lt.mpr op.1)) (.no (decide_eq_false op.2)
    (.no (decide_eq_false (Nat.not_lt.mpr num.1)) (.no (decide_eq_false (Nat.not_le.mpr num.2))
    (.assign (.assign .refl)))))))

theorem readA_guard (pending : Pending s) (pass : ¬Rejected B.arguments s) (op : TakesA s) :
    Number (word s) := by
  have pre : Run B.arguments s (B.arguments.drop 4) (clearArgs s) :=
    .assign (.assign (.no (decide_eq_false (Nat.not_lt.mpr op.1)) (.no (decide_eq_false op.2) .refl)))
  have live := noReject pass pre
  have bad := bad_argument (s := clearArgs s) pending
  by_cases lo : word s < 128
  · exact False.elim (live (bad.before (.yes (decide_eq_true lo) .refl)))
  by_cases hi : word s ≥ 3000000
  · exact False.elim (live (bad.before (.no (decide_eq_false lo) (.yes (decide_eq_true hi) .refl))))
  exact ⟨Nat.le_of_not_gt lo, Nat.lt_of_not_ge hi⟩

theorem at_run (seven : s.regs R.tag = 7) : Run afterA s B.index_argument s :=
  .yes (decide_eq_true seven) .refl

theorem unary_run (other : s.regs R.tag ≠ 7) (unary : s.regs R.tag ≠ 5) :
    Run afterA s B.emit_step s :=
  .no (decide_eq_false other) (.yes (decide_eq_true unary) .refl)

private theorem mp_run (five : s.regs R.tag = 5) : Run afterA s (B.arguments.drop 10) s :=
  .no (decide_eq_false (show s.regs R.tag ≠ 7 by omega))
    (.no (decide_eq_false (fun ne => ne five)) .refl)

theorem readB_run (five : s.regs R.tag = 5) (num : Number (word s)) :
    Run afterA s B.emit_step (readB s) :=
  (mp_run five).trans (.no (decide_eq_false (Nat.not_lt.mpr num.1))
    (.no (decide_eq_false (Nat.not_le.mpr num.2)) (.assign (.assign (.jump .refl)))))

theorem readB_guard (pending : Pending s) (pass : ¬Rejected afterA s) (five : s.regs R.tag = 5) :
    Number (word s) := by
  have live := noReject pass (mp_run five)
  by_cases lo : word s < 128
  · exact False.elim (live (.stop pending (.yes (decide_eq_true lo) .refl)))
  by_cases hi : word s ≥ 3000000
  · exact False.elim (live (.stop pending (.no (decide_eq_false lo) (.yes (decide_eq_true hi) .refl))))
  exact ⟨Nat.le_of_not_gt lo, Nat.lt_of_not_ge hi⟩

abbrev readName (s : St) := shift (setReg s R.name (word s))
abbrev index (s : St) := s.mem (s.regs R.name + 4)
abbrev lookup (s : St) := setReg s R.b (index s)
abbrev insertName (s : St) :=
  let i := s.regs R.indices + 1
  store (setReg (setReg (lookup s) R.indices i) R.b i) (s.regs R.name + 4) i
abbrev Delimiter (v : Nat) := v = 59 ∨ v = 0

theorem readName_run (name : 3000000 ≤ word s) (sep : Delimiter (word (readName s))) :
    Run B.index_argument s B.resolve_index (readName s) := by
  refine .assign (.no (decide_eq_false (Nat.not_lt.mpr name)) (.assign ?_))
  rcases sep with semi | stop
  · exact .yes (decide_eq_true semi) .refl
  · have ne : word (readName s) ≠ 59 := by omega
    exact .no (decide_eq_false ne) (.no (decide_eq_false (fun h => h stop)) (.label .refl))

theorem readName_guard (pending : Pending s) (pass : ¬Rejected B.index_argument s) :
    3000000 ≤ word s ∧ Delimiter (word (readName s)) := by
  by_cases lo : word s < 3000000
  · exact False.elim (pass ((bad_index (s := setReg s R.name (word s)) pending).before
      (.assign (.yes (decide_eq_true lo) .refl))))
  refine ⟨Nat.le_of_not_gt lo, ?_⟩
  by_cases semi : word (readName s) = 59
  · exact .inl semi
  by_cases stop : word (readName s) = 0
  · exact .inr stop
  exact False.elim (pass ((bad_index (s := readName s) pending).before (.assign
    (.no (decide_eq_false lo) (.assign (.no (decide_eq_false semi) (.yes (decide_eq_true stop) .refl)))))))

theorem fresh_run (six : s.regs R.tag = 6) (zero : index s = 0) :
    Run B.resolve_index s B.emit_step (insertName s) :=
  .assign (.no (decide_eq_false (show s.regs R.tag ≠ 7 by omega))
    (.no (decide_eq_false (fun ne => ne zero)) (.assign (.assign (.store (.jump .refl))))))

theorem fresh_guard (pending : Pending s) (pass : ¬Rejected B.resolve_index s)
    (six : s.regs R.tag = 6) : index s = 0 := by
  by_cases zero : index s = 0
  · exact zero
  exact False.elim (pass ((duplicate (s := lookup s) pending).before (.assign
    (.no (decide_eq_false (show s.regs R.tag ≠ 7 by omega)) (.yes (decide_eq_true zero) .refl)))))

theorem earlier_run (seven : s.regs R.tag = 7) (used : index s ≠ 0) :
    Run B.resolve_index s B.emit_step (lookup s) :=
  .assign (.yes (decide_eq_true seven) (.no (decide_eq_false used) (.label .refl)))

theorem earlier_guard (pending : Pending s) (pass : ¬Rejected B.resolve_index s)
    (seven : s.regs R.tag = 7) : index s ≠ 0 := fun zero =>
  pass ((bad_index (s := lookup s) pending).before
    (.assign (.yes (decide_eq_true seven) (.yes (decide_eq_true zero) .refl))))

end FormLang.Stage2.LogicParserGuest.Tactics
