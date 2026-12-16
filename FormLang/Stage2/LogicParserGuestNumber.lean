import FormLang.Stage2.LogicParserGuestLetter

/-! `numeral` consumes the entire maximal digit run. The guest accumulates
at most five digits, initially stores 127, and overwrites that same word
only for a short, delimited argument. Both error branches still advance
the token pointer and return to `lex`. -/
namespace FormLang.Stage2.LogicParserGuest
open LogicSource (Bytes decimal digit)
open SelfHost SelfHost.Stage1

variable {s : St} {a : Names} {c stop : Nat} {pre ds : Bytes}

private def digitValue (s : St) :=
  let p := s.regs R.n + s.regs R.n
  let q := p + p
  setReg (setReg (setReg s R.p p) R.q q) R.n (q + q + p + s.regs R.ch - 48)

private theorem digit_calc (bound : s.regs R.pc < 786432) (valid : digit c = true)
    (ch : s.regs R.ch = c) (pc : s.regs R.pc = s.regs R.start + pre.length)
    (value : s.regs R.n = decimal (pre.take 5)) :
    ∃ t, Run B.digit s B.next_digit t ∧ t.regs R.n = decimal ((pre ++ [c]).take 5) ∧
      t.regs R.pc = s.regs R.pc ∧ t.regs R.start = s.regs R.start ∧
      t.regs R.tok = s.regs R.tok ∧ t.regs R.heap = s.regs R.heap ∧ t.mem = s.mem := by
  rw [take_snoc]
  have lt := Nat.not_le.mpr bound
  by_cases full : 5 ≤ pre.length
  · have ge : s.regs R.pc ≥ s.regs R.start + 5 := by omega
    rw [ite_eq_left full]
    exact ⟨s,.no (decide_eq_false lt) (.yes (decide_eq_true ge) .refl),value,rfl,rfl,rfl,rfl,rfl⟩
  have small : ¬ s.regs R.pc ≥ s.regs R.start + 5 := by omega
  rw [ite_eq_right full]
  refine ⟨digitValue s,.no (decide_eq_false lt) (.no (decide_eq_false small)
    (.assign (.assign (.assign (.label .refl))))),?_,rfl,rfl,rfl,rfl,rfl⟩
  rw [List.take_of_length_le (by omega)] at value
  have snoc : decimal (pre ++ [c]) = 10 * decimal pre + (c - 48) := by simp [decimal]
  rw [snoc,← value]
  simp only [digitValue,setReg,↓reduceIte]
  simp [digit] at valid
  omega

private def afterDigit (s : St) :=
  setReg (setReg s R.pc (s.regs R.pc+1)) R.ch (s.mem (s.regs R.pc+1))

private theorem next_digit (s : St) : Run B.next_digit s
    (if digit (s.mem (s.regs R.pc+1)) then B.digit else B.number_end) (afterDigit s) := by
  let d := s.mem (s.regs R.pc+1)
  by_cases low : d < 48
  · rw [show digit d = false by simp [digit]; omega]
    exact .assign (.assign (.yes (decide_eq_true low) .refl))
  by_cases ok : d ≤ 57
  · rw [ite_eq_left (show digit d = true by simp [digit]; omega)]
    exact .assign (.assign (.no (decide_eq_false low) (.yes (decide_eq_true ok) .refl)))
  rw [show digit d = false by simp [digit]; omega]
  exact .assign (.assign (.no (decide_eq_false low) (.no (decide_eq_false ok) (.label .refl))))

private theorem digits (ch : s.regs R.ch = c) (valid : digit c = true)
    (pc : s.regs R.pc = s.regs R.start + pre.length)
    (value : s.regs R.n = decimal (pre.take 5))
    (hi : s.regs R.pc + (ds.length+1) ≤ 786432)
    (input : At s.mem (s.regs R.pc+1) (ds ++ [stop]))
    (all : ∀ d ∈ ds, digit d = true) (endRun : digit stop = false) :
    ∃ t, Run B.digit s B.number_end t ∧ t.regs R.n = decimal ((pre ++ c :: ds).take 5) ∧
      t.regs R.pc = s.regs R.pc + (ds.length + 1) ∧ t.regs R.start = s.regs R.start ∧
      t.regs R.tok = s.regs R.tok ∧ t.regs R.heap = s.regs R.heap ∧ t.mem = s.mem ∧ t.regs R.ch = stop := by
  induction ds generalizing s c pre with
  | nil =>
    obtain ⟨r,path,num,cursor,start,tok,heap,mem⟩ := digit_calc hi valid ch pc value
    have step := next_digit r
    rw [cursor,mem,(At_cons.mp input).1,endRun] at step
    exact ⟨_,path.trans step,num,congrArg (·+1) cursor,start,tok,heap,mem,
      by change r.mem (r.regs R.pc+1) = _; rw [cursor,mem,(At_cons.mp input).1]⟩
  | cons x xs ih =>
    rw [List.length_cons] at hi
    obtain ⟨r,path,num,cursor,start,tok,heap,mem⟩ := digit_calc (by omega) valid ch pc value
    have step := next_digit r
    obtain ⟨read,tail⟩ := At_cons.mp input
    rw [cursor,mem,read,ite_eq_left (all x (.head _))] at step
    have here : (afterDigit r).regs R.pc = s.regs R.pc + 1 := congrArg (·+1) cursor
    have first : (afterDigit r).regs R.start = s.regs R.start := start
    have saved : (afterDigit r).mem = s.mem := mem
    have next : (afterDigit r).regs R.ch = x := by
      change r.mem (r.regs R.pc+1) = x; rw [cursor,mem,read]
    obtain ⟨t,last,n,p,a,b,d,e,f⟩ := ih (pre := pre ++ [c]) next (all x (.head _))
      (by rw [here,first,pc]; simp [Nat.add_assoc]) num (by omega) (by rwa [here,saved])
      (fun _ h => all _ (.tail _ h))
    rw [List.append_assoc,List.singleton_append] at n
    exact ⟨t,path.trans (step.trans last),n,by rw [List.length_cons]; omega,a.trans first,
      b.trans tok,d.trans heap,e.trans saved,f⟩

private def written (s : St) (v : Nat) :=
  setReg (store s (s.regs R.tok) v) R.tok (s.regs R.tok+1)

private theorem overwrite (s : St) :
    Run B.emit_number (store s (s.regs R.tok) 127) B.lex (written s (s.regs R.n+128)) := by
  have same : store (store s (s.regs R.tok) 127) (s.regs R.tok) (s.regs R.n+128) =
      store s (s.regs R.tok) (s.regs R.n+128) := by
    refine NamedScalar.State.ext rfl ?_
    funext i; by_cases eq : i = s.regs R.tok <;> simp [store,Isa.upd,eq]
  refine .store ?_
  change Run _ (store (store s (s.regs R.tok) 127) (s.regs R.tok) (s.regs R.n+128)) _ _
  rw [same]; exact .label (.assign (.jump .refl))

private theorem number_end (ch : s.regs R.ch = stop)
    (pc : s.regs R.pc = s.regs R.start + ds.length)
    (num : s.regs R.n = decimal (ds.take 5)) (a : Names) :
    Run B.number_end s B.lex (written s ((numeric ds stop).word a)) := by
  unfold numeric
  by_cases long : s.regs R.pc > s.regs R.start + 5
  · rw [ite_eq_right (by omega)]
    exact .store (.yes (decide_eq_true long) (.assign (.jump .refl)))
  have len : ds.length ≤ 5 := by omega
  rw [List.take_of_length_le len] at num
  by_cases semi : s.regs R.ch = 59
  · rw [ite_eq_left (by omega)]
    change Run _ _ _ (written s (decimal ds + 128))
    rw [← num]; exact .store (.no (decide_eq_false long) (.yes (decide_eq_true semi) (overwrite s)))
  by_cases glued : s.regs R.ch > 32
  · rw [ite_eq_right (by omega)]
    exact .store (.no (decide_eq_false long) (.no (decide_eq_false semi)
      (.yes (decide_eq_true glued) (.assign (.jump .refl)))))
  rw [ite_eq_left (by omega)]
  change Run _ _ _ (written s (decimal ds + 128))
  rw [← num]
  exact .store (.no (decide_eq_false long) (.no (decide_eq_false semi)
    (.no (decide_eq_false glued) (.label (overwrite s)))))

private theorem numeric_valid (a : Names) (valid : digit c = true)
    (all : ∀ d ∈ ds, digit d = true) : (numeric (c :: ds) stop).Valid a := by
  unfold numeric; split
  · rename_i ok
    have lex : LogicSource.Lex (c :: (ds ++ [])) [.number (decimal (c :: ds))] :=
      .token (by simp [digit,LogicSource.space] at *; omega)
        (.number valid ⟨all,by simp⟩ ok.1 rfl) .nil
    exact (lex.number (.head _)).1
  · exact ⟨by decide,by decide,by decide,rfl⟩

/-- Oversized or glued numerals are represented by 127, not by a truncated
successful value. A valid numeral cannot overlap a name or punctuation. -/
theorem numeral (r : Ready s a) (ch : s.regs R.ch = c)
    (data : At s.mem (s.regs R.pc) ((c :: ds) ++ [stop]))
    (hi : s.regs R.pc + (ds.length+1) ≤ 786432) (start : digit c = true)
    (all : ∀ d ∈ ds, digit d = true) (endRun : digit stop = false) :
    ∃ t, Run B.numeral s B.lex t ∧ Moved s t a a (ds.length+1) [numeric (c :: ds) stop] := by
  let b := setReg (setReg s R.start (s.regs R.pc)) R.n 0
  have first : Run B.numeral s B.digit b := .assign (.assign (.label .refl))
  obtain ⟨t,path,num,pc,init,tok,heap,mem,last⟩ := digits (s := b) (pre := []) ch start rfl rfl hi
    (At_cons.mp data).2 all endRun
  have counter : t.regs R.pc = t.regs R.start + (c :: ds).length := by rw [init]; exact pc
  obtain ⟨f,pool⟩ := r.pool
  refine ⟨_,first.trans (path.trans (number_end last counter num a)),
    r.emit (by omega) (by omega) pc (congrArg (·+1) tok) ?_ (f := f) ?_ Below.refl ?_
      Extends.refl (numeric_valid a start all)⟩
  · change t.regs R.heap ≤ _; rw [heap]; change s.regs R.heap ≤ _; omega
  · change Pool s.mem (t.regs R.heap) f a; rw [heap]; exact pool
  · change Isa.upd t.mem (t.regs R.tok) _ = _; rw [mem,tok]; rfl

end FormLang.Stage2.LogicParserGuest
