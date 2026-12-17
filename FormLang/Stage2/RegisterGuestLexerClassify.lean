import FormLang.Stage2.RegisterGuestTable

/-! Execute the classifier of slot 8 in guest test order. Only `link`
distinguishes a leading decimal from a digit inside an identifier. -/
namespace FormLang.Stage2.RegisterGuest.Classify
open NamedParse

private def route (c link : Nat) : Cursor :=
  if initial c then B.letter else if digit c then
    if link = 5050 then B.numeral else B.letter
  else B.delimiter

variable {s : St} {c : Nat}

private theorem dispatch (h : s.mem (s.regs R.p) = c) :
    Run B.classify s (route c (s.regs R.link)) (setReg s R.ch c) := by
  refine Run.assign ?_
  change Run _ (setReg s R.ch (s.mem (s.regs R.p))) _ _
  rw [h]
  unfold route
  by_cases z : c > 122
  · simp only [initial,digit,ite_eq_left z,ite_eq_left (show c > 57 by omega),Bool.false_eq_true,ite_false]
    exact Run.yes (l := .delimiter) (decide_eq_true z) Run.refl
  refine Run.no (decide_eq_false z) ?_
  by_cases lower : c ≥ 97
  · simp only [initial,ite_eq_right z,ite_eq_left lower,ite_true]
    exact Run.yes (l := .letter) (decide_eq_true lower) Run.refl
  refine Run.no (decide_eq_false lower) ?_
  by_cases underscore : c = 95
  · simp only [initial,ite_eq_right z,ite_eq_right lower,ite_eq_left underscore,ite_true]
    exact Run.yes (l := .letter) (decide_eq_true underscore) Run.refl
  refine Run.no (decide_eq_false underscore) ?_
  by_cases hi : c > 90
  · simp only [initial,digit,ite_eq_right z,ite_eq_right lower,ite_eq_right underscore,ite_eq_left hi,
      ite_eq_left (show c > 57 by omega),Bool.false_eq_true,ite_false]
    exact Run.yes (l := .delimiter) (decide_eq_true hi) Run.refl
  refine Run.no (decide_eq_false hi) ?_
  by_cases upper : c ≥ 65
  · simp only [initial,ite_eq_right z,ite_eq_right lower,ite_eq_right underscore,ite_eq_right hi,decide_eq_true upper,ite_true]
    exact Run.yes (l := .letter) (decide_eq_true upper) Run.refl
  refine Run.no (decide_eq_false upper) ?_
  simp only [initial,digit,ite_eq_right z,ite_eq_right lower,ite_eq_right underscore,ite_eq_right hi,decide_eq_false upper,
    Bool.false_eq_true,ite_false]
  by_cases large : c > 57
  · simp only [ite_eq_left large,Bool.false_eq_true,ite_false]
    exact Run.yes (l := .delimiter) (decide_eq_true large) Run.refl
  refine Run.no (decide_eq_false large) ?_
  by_cases small : c < 48
  · simp only [ite_eq_right large,decide_eq_false (show ¬48 ≤ c by omega),Bool.false_eq_true,ite_false]
    exact Run.yes (l := .delimiter) (decide_eq_true small) Run.refl
  refine Run.no (decide_eq_false small) ?_
  simp only [ite_eq_right large,decide_eq_true (show 48 ≤ c by omega),ite_true]
  split
  · rename_i root
    exact Run.yes (l := .numeral) (decide_eq_true root) Run.refl
  · rename_i child
    exact Run.no (decide_eq_false child) (Run.label Run.refl)

theorem initial (h : s.mem (s.regs R.p) = c) (ok : Initial c) :
    Run B.classify s B.letter (setReg s R.ch c) := by
  simpa only [route,(initial_iff c).mpr ok,ite_true] using dispatch h

theorem part (h : s.mem (s.regs R.p) = c) (ok : Part c) (child : s.regs R.link ≠ 5050) :
    Run B.classify s B.letter (setReg s R.ch c) := by
  rcases ok with id | digit
  · exact initial h id
  · simpa only [route,(digit_iff c).mpr digit,ite_true,ite_eq_right child,ite_self] using dispatch h

theorem stop (h : s.mem (s.regs R.p) = c) (ok : ¬Part c) :
    Run B.classify s B.delimiter (setReg s R.ch c) := by
  have a := mt (initial_iff c).mp (fun k => ok (.inl k))
  have d := mt (digit_iff c).mp (fun k => ok (.inr k))
  simpa only [route,ite_eq_right a,ite_eq_right d] using dispatch h

theorem scan (s : St) : Run B.scan s B.classify (setReg s R.link 5050) :=
  Run.assign (Run.label Run.refl)

theorem beginName (h : s.mem (s.regs R.p) = c) (ok : Initial c) :
    Run B.scan s B.letter (setReg (setReg s R.link 5050) R.ch c) :=
  (scan s).trans (initial h ok)

theorem endName (h : s.mem (s.regs R.p) = c) (ok : ¬Part c) (child : s.regs R.link ≠ 5050) :
    Run B.classify s B.name_token (setReg s R.ch c) :=
  (stop h ok).trans (Run.no (decide_eq_false child) Run.refl)

theorem number (h : s.mem (s.regs R.p) = c) (ok : Digit c) :
    Run B.scan s B.numeral (setReg (setReg s R.link 5050) R.ch c) := by
  have small : ¬Initial c := by unfold Digit at ok; unfold Initial; omega
  refine (scan s).trans ?_
  have run := dispatch (s := setReg s R.link 5050) (c := c) h
  change Run _ _ (route c 5050) _ at run
  simpa only [route,ite_eq_right (mt (initial_iff c).mp small),(digit_iff c).mpr ok,ite_true] using run

theorem punctuation (h : s.mem (s.regs R.p) = c) (ok : ¬Part c) :
    Run B.scan s B.punctuation (setReg (setReg s R.link 5050) R.ch c) :=
  (scan s).trans ((stop (s := setReg s R.link 5050) (c := c) h ok).trans
    (Run.yes (l := .punctuation) rfl Run.refl))

end FormLang.Stage2.RegisterGuest.Classify
