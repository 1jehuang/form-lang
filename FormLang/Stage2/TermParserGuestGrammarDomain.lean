import FormLang.Stage2.TermParserGuestGrammarBind

/-! Named domains, chained binders and anonymous arrows. The domain is
parsed before installing its name. A chained binder reuses the keyword
without advancing over a synthetic token on the physical tape. -/
namespace FormLang.Stage2.TermParserGuest.Grammar
open TermSource SelfHost.Stage1

variable {c : Context} {ks : Stack} {l : Scope} {ws xs : Bytes} {ts : Tape} {s u : St}
  {k gap : Bool} {f : Expr}

private theorem bodyStart (h : Inv c ks l ws (⟨.rpar,gap⟩ :: ts) s)
    (ok : Success B.binder_separator s u) (tag : s.regs R.tag = closeOp k)
    (depth : sp ks ≤ 10516) :
    ∃ start t, BodyStart k ts start ∧ Starts c ks l ws t u start ∧ t.regs R.n = s.regs R.n := by
  have close : s.mem (s.regs R.tok) ≠ 45 := by rw [h.input.tag]; decide
  by_cases chained : s.mem (s.regs R.tok+3) = 40
  · obtain ⟨b,tail,rfl⟩ := h.input.next.read chained
    exact ⟨_,advance s,.more,.domain h.next (ok.after (.no (decide_eq_false close)
      (.assign (.yes (decide_eq_true chained) .refl)))) tag depth,rfl⟩
  cases k with
  | false =>
    have pi : s.regs R.tag ≠ 5 := by rw [tag]; decide
    by_cases comma : s.mem (s.regs R.tok+3) = 44
    · obtain ⟨b,tail,rfl⟩ := h.input.next.read comma
      exact ⟨_,advance (advance s),.pi,.term h.next.next (ok.after (.no (decide_eq_false close)
        (.assign (.no (decide_eq_false chained) (.no (decide_eq_false pi)
          (.no (decide_eq_false (not_not_intro comma)) (.jump (.assign (.jump .refl))))))))),rfl⟩
    · exact False.elim ((ok.after (q := B.invalid) (t := advance s) (.no (decide_eq_false close)
        (.assign (.no (decide_eq_false chained) (.no (decide_eq_false pi)
          (.yes (decide_eq_true comma) .refl)))))).invalid h.dirty)
  | true =>
    have lam : s.regs R.tag = 5 := tag
    have next : Success B.lambda_body (advance s) u := ok.after (.no (decide_eq_false close)
      (.assign (.no (decide_eq_false chained) (.yes (decide_eq_true lam) .refl))))
    obtain ⟨maps,body⟩ := required next h.dirty
    change s.mem (s.regs R.tok+3) = 62 at maps
    obtain ⟨b,tail,rfl⟩ := h.input.next.read maps
    exact ⟨_,advance (advance s),.lam,.term h.next.next (body.after (.label (.assign (.jump .refl)))),rfl⟩

private theorem startDomain (h : Inv c ks l ws ts s) (ok : Success B.domain s u)
    (tag : s.regs R.tag = closeOp k) (depth : sp ks ≤ 10516) :
    ∃ b n x d tail prev v t, ts = ⟨.lpar,b⟩ :: ⟨.ident n,x⟩ :: ⟨.colon,d⟩ :: tail ∧
      Matches c.e.tab (some n) v ∧ Inv c (⟨3,prev,v,closeOp k⟩ :: ks) l ws tail t ∧
      Success B.term_start t u ∧ t.regs R.n = s.regs R.n := by
  obtain ⟨lp,more⟩ := required ok h.dirty
  obtain ⟨id,more⟩ := required more h.dirty
  obtain ⟨colon,more⟩ := required more h.dirty
  change s.mem (s.regs R.tok) = 40 at lp
  change s.mem (s.regs R.tok+3) = 1 at id
  change s.mem (s.regs R.tok+6) = 58 at colon
  obtain ⟨b,ts,rfl⟩ := h.input.read lp
  obtain ⟨n,x,ts,rfl⟩ := h.input.next.read id
  obtain ⟨d,tail,rfl⟩ := h.input.next.next.read colon
  let p := s.regs R.stack
  let v := (store s p 3).mem (s.regs R.tok + 4)
  let saved := store (store (store s p 3) (p+2) v) (p+3) (s.regs R.tag)
  let t := setReg (push saved) R.tok (s.regs R.tok + 9)
  have arg : c.e.tab.valid n ∧ v = c.e.tab.addr n := by
    have lo := h.input.lo
    have ptr := h.stack
    change c.e.tab.valid n ∧ Isa.upd s.mem (s.regs R.stack) 3 (s.regs R.tok+4) = _
    rw [upd_apply,ite_eq_right (by omega)]
    exact h.input.next.arg
  have block : SlotAt saved.mem (saved.regs R.stack) ⟨3,s.mem (p+1),v,closeOp k⟩ := by
    constructor <;> simp [saved,store,p,tag]
  have cells : Inv c ks l ws _ saved := ((h.cell (i := 0) 3 (by decide)).cell
    (i := 2) v (by decide)).cell (i := 3) _ (by decide)
  have entered := (cells.push depth block).next.next.next
  exact ⟨_,_,_,_,tail,_,v,t,rfl,named_slot arg.1 arg.2,
    entered.same (by constructor <;> constructor <;> rfl),
    more.after (.store (.store (.store (.assign (.assign (.jump .refl)))))),rfl⟩

theorem domain (sub : TermsAt c u (ks.length+1)) (h : Inv c ks l ws ts s)
    (ok : Success B.domain s u) (tag : s.regs R.tag = closeOp k) (depth : sp ks ≤ 10516)
    (level : l.length ≤ ks.length) (room : s.regs R.n ≤ allowance c.e.mode ks) (gap : Bool) :
    Result c ks l ws (⟨.binder k,gap⟩ :: ts) .term u := by
  obtain ⟨b,n,x,d,tail,prev,v,t,rfl,name,inv,start,count⟩ := startDomain h ok tag depth
  obtain ⟨a,mid,as,_,dom,code,ret⟩ := sub rfl (by omega) (by rw [count,allowance_next]; omega)
    (.term inv start)
  obtain ⟨r,inv,returned,slot,_,peak,cap⟩ := ret.pop
  have done : Success B.domain_done r u := returned
  obtain ⟨close,body⟩ := required done inv.dirty
  change r.mem (r.regs R.tok) = 41 at close
  obtain ⟨g,mid,rfl⟩ := inv.input.read close
  let t := store r (r.regs R.stack) 5
  have installed : SlotAt t.mem (t.regs R.stack) ⟨5,prev,v,closeOp k⟩ := by
    constructor <;> simp [t,store]
    · exact slot.peak
    · exact slot.arg
    · exact slot.op
  have entry : Success B.openBinder t u := body.after (.store (.label .refl))
  obtain ⟨a₁,opened,sep,tag,depth,charge⟩ := openBinder (f := a)
    (inv.cell (i := 0) 5 (by decide)) entry installed name peak depth level
    (show r.regs R.n ≤ allowance c.e.mode ks + 257 by unfold allowance; omega)
  obtain ⟨start,t,body,opened,count⟩ := bodyStart opened sep tag depth
  obtain ⟨e,rest,bs,_,term,emitted,ret⟩ := sub rfl (by simp [level])
    (by rw [count]; exact charge) opened
  obtain ⟨q,out⟩ := closeBinder (f := a) ret
  refine ⟨_,rest,_,q,.binder dom body term,.bind code emitted,?_⟩
  simpa only [List.append_assoc] using out

/-- The arrow's domain has already been emitted. Its zero lexical entry
shifts any references to enclosing named binders by one. -/
theorem arrow (sub : TermsAt c u (ks.length+1)) (h : Inv c ks l (ws ++ xs) (⟨.arrow,gap⟩ :: ts) s)
    (ok : Success B.anonymous s u) (code : Emits (TermQuote.expand c.e.snap) c.g l f xs)
    (peak : s.regs R.peak = f.depth) (depth : sp ks ≤ 10516) (level : l.length ≤ ks.length)
    (room : s.regs R.n ≤ allowance c.e.mode ks + 257) :
    Result c ks l ws (⟨.arrow,gap⟩ :: ts) (.suffix f) u := by
  let p := s.regs R.stack
  let t := store (store (store s (p+2) 0) (p+3) 4) p 5
  have entry : Success B.openBinder t u := ok.after (.store (.store (.store (.jump .refl))))
  have block : SlotAt t.mem (t.regs R.stack) ⟨5,s.mem (p+1),0,closeOp false⟩ := by
    constructor <;> simp [t,store,p,closeOp]
  have saved : Inv c ks l (ws ++ xs) _ t := ((h.cell (i := 2) 0 (by decide)).cell
    (i := 3) 4 (by decide)).cell (i := 0) 5 (by decide)
  obtain ⟨r,opened,sep,_,_,charge⟩ := openBinder (f := f) saved entry block
    (anonymous_slot _) peak depth level room
  have here : r.mem (r.regs R.tok) = 45 := opened.input.tag
  have body : Success B.term_start (advance r) u := sep.after
    (.yes (decide_eq_true here) (.assign (.jump .refl)))
  obtain ⟨e,rest,ys,_,read,emitted,ret⟩ := sub (s := advance r) rfl
    (by simp [level]) charge (.term opened.next body)
  obtain ⟨q,out⟩ := closeBinder (f := f) ret
  refine ⟨_,rest,_,q,.arrow read,.bind code emitted,?_⟩
  simpa only [List.append_assoc] using out

end FormLang.Stage2.TermParserGuest.Grammar
