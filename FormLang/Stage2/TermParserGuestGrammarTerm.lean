import FormLang.Stage2.TermParserGuestGrammarAtom
import FormLang.Stage2.TermParserGuestGrammarDomain

/-!
Close the two loops in the parser. The recursive term call always adds
one physical frame (including a chained binder). A suffix iteration at
the same call depth strictly raises `peak`. Both bounds are obtained from
executed guards. No parse tree or execution step budget is an input.
-/
namespace FormLang.Stage2.TermParserGuest.Grammar
open TermSource

variable {c : Context} {ks : Stack} {l : Scope} {ws xs : Bytes} {ts : Tape} {s u : St}
  {f x : Expr}

private theorem choose (h : Inv c ks l ws ts s) (ok : Success B.suffix s u) :
    s.regs R.peak ≤ 128 ∧ ((∃ b rest, ts = ⟨.arrow,b⟩ :: rest ∧ Success B.anonymous s u) ∨
      follows ts = .apply ∧ Success B.another s u ∨ follows ts = .stop ∧ Success B.returned s u) := by
  obtain ⟨bound,next⟩ := shallow ok
  refine ⟨bound,?_⟩
  by_cases arrow : s.mem (s.regs R.tok) = 45
  · obtain ⟨b,rest,rfl⟩ := h.input.read arrow
    exact .inl ⟨b,rest,rfl,next.after (.yes (decide_eq_true arrow) .refl)⟩
  right
  by_cases gap : s.mem (s.regs R.tok+2) = 0
  · exact .inr ⟨h.input.stop arrow (fun bad => bad.1 gap),next.after
      (.no (decide_eq_false arrow) (.yes (decide_eq_true gap) .refl))⟩
  by_cases id : s.mem (s.regs R.tok) = 1
  · exact .inl ⟨h.input.apply_iff.mpr ⟨gap,.inl id⟩,next.after
      (.no (decide_eq_false arrow) (.no (decide_eq_false gap) (.yes (decide_eq_true id) .refl)))⟩
  by_cases sort : s.mem (s.regs R.tok) = 2
  · exact .inl ⟨h.input.apply_iff.mpr ⟨gap,.inr (.inl sort)⟩,next.after
      (.no (decide_eq_false arrow) (.no (decide_eq_false gap) (.no (decide_eq_false id)
      (.yes (decide_eq_true sort) .refl))))⟩
  by_cases quote : s.mem (s.regs R.tok) = 12
  · exact .inl ⟨h.input.apply_iff.mpr ⟨gap,.inr (.inr (.inl quote))⟩,next.after
      (.no (decide_eq_false arrow) (.no (decide_eq_false gap) (.no (decide_eq_false id)
      (.no (decide_eq_false sort) (.yes (decide_eq_true quote) .refl)))))⟩
  by_cases lp : s.mem (s.regs R.tok) = 40
  · exact .inl ⟨h.input.apply_iff.mpr ⟨gap,.inr (.inr (.inr lp))⟩,next.after
      (.no (decide_eq_false arrow) (.no (decide_eq_false gap) (.no (decide_eq_false id)
      (.no (decide_eq_false sort) (.no (decide_eq_false quote) (.yes (decide_eq_true lp) .refl))))))⟩
  · exact .inr ⟨h.input.stop arrow (by unfold CanApply; omega),next.after
      (.no (decide_eq_false arrow) (.no (decide_eq_false gap) (.no (decide_eq_false id)
      (.no (decide_eq_false sort) (.no (decide_eq_false quote) (.no (decide_eq_false lp) (.jump .refl)))))))⟩

private theorem applyApp (h : Inv c ks l ws ts s) (ok : Success B.after_atom s u)
    (peak : s.regs R.peak = f.depth) (tmp : s.regs R.tmp = x.depth) (app : s.regs R.app = 1)
    (room : s.regs R.n ≤ 600000) :
    ∃ t, Inv c ks l (ws ++ [6,0]) ts t ∧ Success B.suffix t u ∧
      t.regs R.peak = (Expr.app f x).depth ∧ t.regs R.n = s.regs R.n + 1 := by
  have nonzero : s.regs R.app ≠ 0 := by omega
  have selection : ∃ t, Same s t ∧ Success B.applyApp t u ∧ t.regs R.peak = max f.depth x.depth := by
    by_cases bigger : s.regs R.peak ≥ s.regs R.tmp
    · exact ⟨s,by constructor <;> constructor <;> rfl,
        ok.after (.no (decide_eq_false nonzero) (.yes (decide_eq_true bigger) .refl)),by omega⟩
    · refine ⟨setReg s R.peak (s.regs R.tmp),by constructor <;> constructor <;> rfl,
        ok.after (.no (decide_eq_false nonzero) (.no (decide_eq_false bigger) (.assign (.label .refl)))),?_⟩
      change s.regs R.tmp = _; omega
  obtain ⟨r,same,first,height⟩ := selection
  let q := setReg r R.peak (r.regs R.peak+1)
  have inv : Inv c ks l ws ts q := (h.same same).same (by constructor <;> constructor <;> rfl)
  exact ⟨pair q 6 0,inv.pair _ _ (show r.regs R.n ≤ 600000 by rw [same.n]; exact room),
    first.after (.assign (.store (.store (.assign (.assign (.jump .refl)))))),
    congrArg (·+1) height,congrArg (·+1) same.n⟩

private theorem another (reflect : Reflect) (sub : TermsAt c u (ks.length+1))
    (depth : sp ks ≤ 10516) (level : l.length ≤ ks.length)
    (h : Inv c ks l (ws ++ xs) ts s) (ok : Success B.another s u)
    (peak : s.regs R.peak = f.depth) (bound : s.regs R.peak ≤ 128)
    (room : s.regs R.n ≤ allowance c.e.mode ks + 1 + 2*f.depth) :
    ∃ x mid ys t, Reads .atom ts x mid ∧ Emits (TermQuote.expand c.e.snap) c.g l x ys ∧
      Inv c ks l (ws ++ (xs ++ ys ++ [6,0])) mid t ∧ Success B.suffix t u ∧
      t.regs R.peak = (Expr.app f x).depth ∧
      t.regs R.n ≤ allowance c.e.mode ks + 1 + 2*(Expr.app f x).depth := by
  let r := setReg s R.app 1
  have head : Success B.atom r u := ok.after (.assign (.jump .refl))
  obtain ⟨x,mid,ys,t,read,code,inv,done,tmp,kept,app,n⟩ := atom reflect sub
    (h.same (by constructor <;> constructor <;> rfl)) head depth level
    (show s.regs R.n ≤ allowance c.e.mode ks + 257 by omega)
  change t.regs R.n ≤ max (s.regs R.n + 1) c.e.mode.limit at n
  have spare : c.e.mode.limit ≤ allowance c.e.mode ks := Nat.le_add_right _ _
  have safe := allowance_safe (mode := c.e.mode) (n := t.regs R.n) depth (by omega)
  obtain ⟨q,out,next,new,count⟩ := applyApp (f := f) inv done (kept.trans peak) tmp app safe
  refine ⟨_,mid,ys,q,read,code,?_,next,new,?_⟩
  · simpa only [List.append_assoc] using out
  · simp only [Expr.depth]; omega

private theorem suffix (reflect : Reflect) (sub : TermsAt c u (ks.length+1))
    (depth : sp ks ≤ 10516) (level : l.length ≤ ks.length)
    (h : Inv c ks l (ws ++ xs) ts s) (ok : Success B.suffix s u)
    (code : Emits (TermQuote.expand c.e.snap) c.g l f xs) (peak : s.regs R.peak = f.depth)
    (room : s.regs R.n ≤ allowance c.e.mode ks + 1 + 2*f.depth)
    (fuel : Nat) (enough : 129 ≤ f.depth + fuel) : Result c ks l ws ts (.suffix f) u := by
  induction fuel generalizing f xs ts s with
  | zero => have := (choose h ok).1; omega
  | succ n ih =>
    obtain ⟨bound,step⟩ := choose h ok
    rcases step with ⟨b,rest,rfl,arr⟩ | ⟨more,go⟩ | ⟨stop,done⟩
    · exact arrow sub h arr code peak depth level (by omega)
    · obtain ⟨x,mid,ys,t,read,emit,inv,next,new,cap⟩ := another reflect sub depth level h go peak bound room
      obtain ⟨e,rest,as,q,tail,actions,out⟩ := ih inv next (.app code emit) new cap
        (by simp only [Expr.depth]; omega)
      exact ⟨e,rest,as,q,.app more read tail,actions,out⟩
    · exact ⟨_,_,_,_,.done stop,code,h.returned done peak⟩

private theorem plain (reflect : Reflect) (sub : TermsAt c u (ks.length+1))
    (depth : sp ks ≤ 10516) (level : l.length ≤ ks.length)
    (h : Inv c ks l ws ts s) (ok : Success B.atom s u) (app : s.regs R.app = 0)
    (room : s.regs R.n ≤ allowance c.e.mode ks) : Result c ks l ws ts .term u := by
  obtain ⟨f,mid,xs,t,read,code,inv,done,tmp,_,same,n⟩ := atom reflect sub h ok depth level (by omega)
  let r := setReg t R.peak (t.regs R.tmp)
  have first : Success B.suffix r u := done.after
    (.yes (decide_eq_true (same.trans app)) (.assign (.label .refl)))
  have spare : c.e.mode.limit ≤ allowance c.e.mode ks := Nat.le_add_right _ _
  obtain ⟨e,rest,as,q,tail,actions,out⟩ := suffix reflect sub depth level
    (inv.same (by constructor <;> constructor <;> rfl)) first code tmp
    (show t.regs R.n ≤ _ by omega) 129 (by omega)
  exact ⟨e,rest,as,q,.plain read tail,actions,out⟩

private theorem termStep (reflect : Reflect) (sub : TermsAt c u (ks.length+1))
    (h : Inv c ks l ws ts s) (ok : Success B.term_start s u) (depth : sp ks ≤ 10516)
    (level : l.length ≤ ks.length) (room : s.regs R.n ≤ allowance c.e.mode ks) :
    Result c ks l ws ts .term u := by
  obtain ⟨_,go⟩ := shallow ok
  let t := advance (setReg s R.tag (s.mem (s.regs R.tok)))
  by_cases pi : s.mem (s.regs R.tok) = 4
  · obtain ⟨b,rest,rfl⟩ := h.input.read pi
    have dom : Success B.domain t u := go.after (.yes (decide_eq_true pi) (.assign (.assign (.label .refl))))
    exact domain (k := false) sub (h.next.same (by constructor <;> constructor <;> rfl)) dom pi
      depth level room b
  by_cases lam : s.mem (s.regs R.tok) = 5
  · obtain ⟨b,rest,rfl⟩ := h.input.read lam
    have dom : Success B.domain t u := go.after
      (.no (decide_eq_false pi) (.yes (decide_eq_true lam) (.assign (.assign (.label .refl)))))
    exact domain (k := true) sub (h.next.same (by constructor <;> constructor <;> rfl)) dom lam
      depth level room b
  have head : Success B.atom (setReg s R.app 0) u := go.after
    (.no (decide_eq_false pi) (.no (decide_eq_false lam) (.assign (.jump .refl))))
  exact plain reflect sub depth level (h.same (by constructor <;> constructor <;> rfl)) head rfl room

/-- Complete term recursion, for any saved stack, lexical environment,
initial output prefix, declaration kind and unconsumed token suffix. -/
theorem terms (reflect : Reflect) (c : Context) (u : St) (d : Nat) : TermsAt c u d := by
  suffices ∀ fuel depth : Nat, 130 ≤ depth + fuel → TermsAt c u depth from @this 130 d (by omega)
  intro fuel
  induction fuel with
  | zero =>
    intro depth more ks l ws ts s len _ _ beginTerm
    have := beginTerm.depth
    unfold sp at this; omega
  | succ n ih =>
    intro depth more ks l ws ts s len level room beginTerm
    subst depth
    have sub := @ih (ks.length+1) (by omega)
    have fit := beginTerm.depth
    cases beginTerm with
    | term h ok => exact termStep reflect sub h ok fit level room
    | domain h ok tag _ => exact domain sub h ok tag fit level room _

end FormLang.Stage2.TermParserGuest.Grammar
