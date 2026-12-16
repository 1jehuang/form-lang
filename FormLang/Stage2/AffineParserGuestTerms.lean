import FormLang.Stage2.AffineParserGuestDispatch

/-! The `term` loop checks one nonempty token at a time, emits each
accepted pair in order, then compares `tok` with the start of `by`. In
particular, a trailing plus causes a final empty-loop rejection. -/
namespace FormLang.Stage2.AffineParserGuest
open AffineSource AffineCheck SelfHost SelfHost.Stage1

variable {s t u : St} {w sep : Token} {ws : List Token} {a : Term} {ts : List Term}

@[simp] theorem term_width (a : Term) : a.words.length = 2 := by cases a <;> rfl

@[simp] theorem terms_width (ts : List Term) : (ts.flatMap Term.words).length = 2*ts.length := by
  induction ts with
  | nil => rfl
  | cons a ts ih =>
    rw [List.flatMap_cons,List.length_append,term_width,ih,List.length_cons]; omega

structure Wrote (s t : St) (ts : List Term) : Prop where
  data : At t.mem (s.regs R.out) (ts.flatMap Term.words)
  keep : ∀ i, i < s.regs R.out → t.mem i = s.mem i
  out : t.regs R.out = s.regs R.out + 2*ts.length
  terms : t.regs R.terms = s.regs R.terms + ts.length
  count : t.regs R.count = s.regs R.count

private theorem Wrote.next (x : Wrote s t [a]) (y : Wrote (setReg t R.tok (t.regs R.tok+2)) u ts) :
    Wrote s u (a :: ts) := by
  have endAt : t.regs R.out = s.regs R.out + 2 := x.out
  have after : Wrote t u ts := ⟨y.data,y.keep,y.out,y.terms,y.count⟩
  refine ⟨?_,fun i hi => (after.keep i (by omega)).trans (x.keep i hi),?_,?_,after.count.trans x.count⟩
  · have first : At t.mem (s.regs R.out) a.words := by
      simpa only [List.flatMap_cons,List.flatMap_nil,List.append_nil] using x.data
    rw [List.flatMap_cons,At_append,term_width,← endAt]
    refine ⟨At_frame first ?_,after.data⟩
    intro i _ hi
    rw [term_width] at hi
    exact after.keep i (by omega)
  · rw [after.out,endAt,List.length_cons]; omega
  · rw [after.terms,x.terms,List.length_cons,List.length_cons,List.length_nil]; omega

private def emitted (t : St) :=
  let p := t.regs R.out
  let u := store (store t p (t.regs R.kind)) (p+1) (t.regs R.val)
  let u := setReg (setReg u R.out (p+2)) R.terms (t.regs R.terms+1)
  setReg u R.tok (t.regs R.tok+2)

private theorem emit (op : Operand s t a) :
    ∃ u, Run B.emit t B.more u ∧ Wrote s u [a] ∧
      u.regs R.tok = s.regs R.tok + 2 ∧ u.regs R.tail = s.regs R.tail := by
  refine ⟨emitted t,.store (.store (.assign (.assign (.assign .refl)))),
    ⟨?_,?_,congrArg (·+2) op.out,congrArg (·+1) op.terms,op.count⟩,
    congrArg (·+2) op.tok,op.tail⟩
  · rw [List.flatMap_cons,List.flatMap_nil,List.append_nil,← op.words,← op.out]
    simp [emitted,setReg,store,At_cons]
  · intro i hi
    change Isa.upd (Isa.upd t.mem (t.regs R.out) (t.regs R.kind)) (t.regs R.out+1) (t.regs R.val) i = _
    rw [op.out,op.mem,upd_apply,ite_eq_right (by omega),upd_apply,ite_eq_right (by omega)]

private theorem head_atom (h : Tail (w :: ws) ts) : ∃ a, Atom w a := by
  cases h with
  | last x | plus x _ => exact ⟨_,x⟩

private theorem next_atom (h : Tail (w :: sep :: ws) ts) (len : 2 ≤ ws.length) :
    sep = [43] ∧ ∃ rest, Tail ws rest := by
  cases h with
  | last => contradiction
  | plus _ more => exact ⟨rfl,_,more⟩

/-- No pre-parsed term list, number of iterations, or validity premise.
The two fixed suffix tokens were tested at the preceding keyword guards. -/
theorem term_run {s : St} (ws : List Token) (zero : s.mem 524287 = 0)
    (rows : Rows s.mem (s.regs R.tok) ws) (stop : s.regs R.tail = s.regs R.tok + 2*ws.length)
    (above : 2097155 ≤ s.regs R.out) :
    (Rejected B.term s ∧ ¬∃ ts, Tail (ws ++ [byWord,affineWord]) ts) ∨
    ∃ t ts, Run B.term s B.publish t ∧ Tail (ws ++ [byWord,affineWord]) ts ∧ Wrote s t ts := by
  match ws with
  | [] =>
    have empty : s.regs R.tok ≥ s.regs R.tail := by rw [stop]; exact Nat.le_refl _
    refine .inl ⟨⟨s,.yes (decide_eq_true empty) .refl,zero⟩,?_⟩
    rintro ⟨_,h⟩
    cases h
  | w :: rest =>
    rw [List.length_cons] at stop
    have nonempty : ¬s.regs R.tok ≥ s.regs R.tail := by omega
    have enter : Run B.term s B.atom s := .no (decide_eq_false nonempty) .refl
    rcases operand zero rows.1 with ⟨reject,bad⟩ | ⟨a,t,atom,read,op⟩
    · exact .inl ⟨enter.reject reject,fun ⟨_,tail⟩ => bad (head_atom tail)⟩
    obtain ⟨u,write,wrote,tok,tail⟩ := emit op
    have head := enter.trans (read.trans write)
    match rest with
    | [] =>
      have finish : u.regs R.tok = u.regs R.tail := by rw [tok,tail,stop]; rfl
      exact .inr ⟨u,[a],head.trans (.yes (decide_eq_true finish) .refl),.last atom,wrote⟩
    | sep :: vs =>
      rw [List.length_cons] at stop
      have more : u.regs R.tok ≠ u.regs R.tail := by omega
      have atPlus : Run B.term s B.plus u := head.trans (.no (decide_eq_false more) .refl)
      have saved : Rows u.mem (u.regs R.tok) (sep :: vs) := by
        rw [tok]; exact rows.2.saved fun i hi => wrote.keep i (by omega)
      have clean := (wrote.keep 524287 (by omega)).trans zero
      have length : 2 ≤ (vs ++ [byWord,affineWord]).length := by simp
      by_cases plus : u.mem (u.mem (u.regs R.tok)) = 43
      · let v := setReg u R.tok (u.regs R.tok+2)
        have advance : Run B.term s B.term v := atPlus.trans
          (.no (decide_eq_false (fun h => h plus)) (.assign (.jump .refl)))
        have last : v.regs R.tail = v.regs R.tok + 2*vs.length := by
          change u.regs R.tail = u.regs R.tok+2+2*vs.length; omega
        have out : 2097155 ≤ v.regs R.out := by
          change 2097155 ≤ u.regs R.out; rw [wrote.out]; omega
        rcases term_run (s := v) vs clean saved.2 last out with ⟨reject,bad⟩ | ⟨z,ts,run,grammar,done⟩
        · exact .inl ⟨advance.reject reject,fun ⟨_,h⟩ => bad (next_atom h length).2⟩
        · have eq := (saved.1.mark (by decide : Mark 43)).mp plus
          rw [eq]
          exact .inr ⟨z,a :: ts,advance.trans run,.plus atom grammar,wrote.next done⟩
      · exact .inl ⟨⟨u,atPlus.trans (.yes (decide_eq_true plus) .refl),clean⟩,
          fun ⟨_,h⟩ => plus ((saved.1.mark (by decide : Mark 43)).mpr (next_atom h length).1)⟩
termination_by structural ws

end FormLang.Stage2.AffineParserGuest
