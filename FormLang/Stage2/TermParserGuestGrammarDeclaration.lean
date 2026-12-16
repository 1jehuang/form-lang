import FormLang.Stage2.TermParserGuestGrammarTerm

/-!
`declaration` to `commit`. Freshness is tested before either term, for
both kinds of declaration. The tag-1 and tag-2 continuations restore the
same empty lexical scope. No delimiter or unconsumed token is supplied by
the caller, and neither term sees the declaration being parsed.
-/
namespace FormLang.Stage2.TermParserGuest.Grammar
open TermSource SelfHost.Stage1

variable {c : Context} {ws line : Bytes} {ts : Tape} {s u : St} {k : TermKernel.Kind}

/-- The two register values loaded by `declaration` and `header`, which
leave the tape, environment and action prefix untouched. -/
def named (s : St) := setReg (setReg s R.decl (s.mem (s.regs R.tok))) R.name (s.mem (s.regs R.tok+4))

private def outerSlot (s : St) (tag : Nat) : Slot :=
  let p := s.regs R.stack
  ⟨tag,s.mem (p+1),s.mem (p+2),s.mem (p+3)⟩

private def saveOuter (s : St) (tag : Nat) := push (store s (s.regs R.stack) tag)

private theorem outer (h : Inv c [] [] ws ts s) (tag : Nat) :
    Inv c [outerSlot s tag] [] ws ts (saveOuter s tag) := by
  refine (h.cell (i := 0) tag (by decide)).push (by decide) ?_
  constructor <;> simp [outerSlot,store]

private theorem keyword (h : Inv c [] [] ws ts (named s)) (ok : Success B.declaration s u) :
    c.g.length < 16384 ∧ Success B.header (setReg s R.decl (s.mem (s.regs R.tok))) u ∧
    ∃ k b tail, ts = ⟨.decl k,b⟩ :: tail ∧ c.decl = k.opcode := by
  by_cases full : s.regs R.globals ≥ 16384
  · exact False.elim ((ok.after (q := B.invalid) (.yes (decide_eq_true full) .refl)).invalid h.dirty)
  have cap : c.g.length < 16384 := by rw [← h.globals]; exact Nat.lt_of_not_ge full
  have decl : s.mem (s.regs R.tok) = c.decl := h.decl
  let t := setReg s R.decl (s.mem (s.regs R.tok))
  have read : Success (B.declaration.drop 2) t u := ok.after (.no (decide_eq_false full) (.assign .refl))
  by_cases defn : s.mem (s.regs R.tok) = 7
  · obtain ⟨b,tail,rfl⟩ := h.input.read defn
    exact ⟨cap,read.after (.yes (decide_eq_true defn) .refl),.defn,b,tail,rfl,decl.symm.trans defn⟩
  · have thm : Success (B.declaration.drop 3) t u := read.after (.no (decide_eq_false defn) .refl)
    obtain ⟨hit,head⟩ := required thm h.dirty
    change s.mem (s.regs R.tok) = 8 at hit
    obtain ⟨b,tail,rfl⟩ := h.input.read hit
    exact ⟨cap,head.after (.label .refl),.thm,b,tail,rfl,decl.symm.trans hit⟩

private theorem header (h : Inv c [] [] ws ts (named s)) (ok : Success B.declaration s u) :
    ∃ k b n x d tail p a op t, ts = ⟨.decl k,b⟩ :: ⟨.ident n,x⟩ :: ⟨.colon,d⟩ :: tail ∧
      c.g.length < 16384 ∧ c.decl = k.opcode ∧ c.e.tab.valid n ∧ c.name = c.e.tab.addr n ∧ n ∉ c.g ∧
      Inv c [⟨1,p,a,op⟩] [] ws tail t ∧ Success B.term_start t u ∧ t.regs R.n = s.regs R.n := by
  obtain ⟨cap,entry,k,b,ts,rfl,decl⟩ := keyword h ok
  obtain ⟨id,afterId⟩ := required entry h.dirty
  change s.mem (s.regs R.tok+3) = 1 at id
  obtain ⟨n,x,ts,rfl⟩ := h.input.next.read id
  have arg : c.e.tab.valid n ∧ s.mem (s.regs R.tok+4) = c.e.tab.addr n := h.input.next.arg
  have name : (named s).regs R.name = c.e.tab.addr n := arg.2
  have check : Success (B.header.drop 2) (named s) u := afterId.after (.assign .refl)
  by_cases dup : (named s).mem ((named s).regs R.name+3) ≠ 0
  · exact False.elim (check.after (q := B.duplicate) (.yes (decide_eq_true dup) .refl)).duplicate
  have fresh : n ∉ c.g := by
    rw [name,h.table arg.1] at dup
    exact number_zero.mp (Decidable.of_not_not dup)
  have rest : Success (B.header.drop 3) (named s) u := check.after (.no (decide_eq_false dup) .refl)
  obtain ⟨colon,after⟩ := required rest h.dirty
  change s.mem (s.regs R.tok+6) = 58 at colon
  obtain ⟨d,tail,rfl⟩ := h.input.next.next.read colon
  let r := setReg (named s) R.tok (s.regs R.tok+9)
  have inv : Inv c [] [] ws tail r := h.next.next.next.same (by constructor <;> constructor <;> rfl)
  exact ⟨k,b,n,x,d,tail,_,_,_,saveOuter r 1,rfl,cap,decl,arg.1,h.name.symm.trans name,fresh,
    outer inv 1,after.after (.assign (.store (.assign (.label .refl)))),rfl⟩

private theorem witness {a : Token} (h : Inv c [] [] ws (a :: ts) s) (ok : Success B.witness s u) :
    Inv c [outerSlot s 2] [] ws ts (advance (saveOuter s 2)) ∧
    Success B.term_start (advance (saveOuter s 2)) u :=
  ⟨(outer h 2).next,ok.after (.store (.assign (.assign (.jump .refl))))⟩

private theorem separator (h : Inv c [] [] ws ts s) (ok : Success B.outer s u)
    (tag : s.regs R.tag = 1) (kind : c.decl = k.opcode) :
    ∃ start p a op t, Separator k ts start ∧ Inv c [⟨2,p,a,op⟩] [] ws start t ∧
      Success B.term_start t u ∧ t.regs R.n = s.regs R.n := by
  have scope : s.regs R.scope = 20000 := h.scope
  have target : s.regs R.tag ≠ 2 := by omega
  have rest : Success (B.outer.drop 2) s u := ok.after (.no (decide_eq_false (not_not_intro scope))
    (.no (decide_eq_false target) .refl))
  cases k with
  | defn =>
    have defn : s.regs R.decl = 7 := h.decl.trans kind
    have enter : Success B.def_value s u := rest.after (.yes (decide_eq_true defn) .refl)
    obtain ⟨assign,after⟩ := required enter h.dirty
    change s.mem (s.regs R.tok) = 61 at assign
    obtain ⟨b,start,rfl⟩ := h.input.read assign
    obtain ⟨post,done⟩ := witness h (after.after (.label .refl))
    exact ⟨_,_,_,_,_,.defn,post,done,rfl⟩
  | thm =>
    have thm : s.regs R.decl ≠ 7 := by rw [h.decl,kind]; decide
    have enter : Success (B.outer.drop 3) s u := rest.after (.no (decide_eq_false thm) .refl)
    obtain ⟨byKw,after⟩ := required enter h.dirty
    obtain ⟨termKw,after⟩ := required after h.dirty
    change s.mem (s.regs R.tok) = 9 at byKw
    change s.mem (s.regs R.tok+3) = 11 at termKw
    obtain ⟨b,ts,rfl⟩ := h.input.read byKw
    obtain ⟨d,start,rfl⟩ := h.input.next.read termKw
    obtain ⟨post,done⟩ := witness h.next (after.after (.assign (.jump .refl)))
    exact ⟨_,_,_,_,_,.thm,post,done,rfl⟩

private theorem endLine (h : Inv c [] [] ws ts s) (ok : Success B.outer s u)
    (tag : s.regs R.tag = 2) : ts = [] ∧ Success B.commit s u := by
  have scope : s.regs R.scope = 20000 := h.scope
  have check : Success B.witness_done s u := ok.after (.no (decide_eq_false (not_not_intro scope))
    (.yes (decide_eq_true tag) .refl))
  by_cases nul : s.mem (s.regs R.tok) = 0
  · exact ⟨h.input.read nul,check.after (.yes (decide_eq_true nul) .refl)⟩
  have rest : Success (B.witness_done.drop 1) s u := check.after (.no (decide_eq_false nul) .refl)
  obtain ⟨lf,after⟩ := required rest h.dirty
  change s.mem (s.regs R.tok) = 10 at lf
  exact ⟨h.input.read lf,after.after (.label .refl)⟩

/-- At `commit` both terms have been emitted in order. The declaration's
own pair is the next write, not an assumed element of the initial frame. -/
theorem declaration (reflect : Reflect) (h : Inv c [] [] ws ts (named s))
    (room : s.regs R.n ≤ c.e.mode.limit) (lexed : Tokens false line ts) (ok : Success B.declaration s u) :
    ∃ row xs t, Line line row ∧ row.name ∉ c.g ∧ c.g.length < 16384 ∧
      c.e.tab.valid row.name ∧ c.name = c.e.tab.addr row.name ∧ c.decl = row.kind.opcode ∧
      Declares (TermQuote.expand c.e.snap) c.g row (xs ++ [row.kind.opcode,0]) ∧
      Inv c [] [] (ws ++ xs) [] t ∧ Success B.commit t u := by
  obtain ⟨k,b,n,x,d,tail,_,_,_,t,rfl,cap,kind,live,name,fresh,inv,start,count⟩ := header h ok
  obtain ⟨a,mid,as,_,target,left,ret⟩ := terms reflect c u 1 rfl (by decide)
    (by rw [count]; unfold allowance; omega) (.term inv start)
  have ha := ret.depth
  obtain ⟨r,inv,returned,_,tag,_,bound⟩ := ret.pop
  obtain ⟨start,_,_,_,q,sep,inv,entered,count⟩ := separator inv returned tag kind
  obtain ⟨e,rest,bs,_,body,right,out⟩ := terms reflect c u 1 rfl (by decide)
    (by rw [count]; unfold allowance; omega) (.term inv entered)
  have he := out.depth
  obtain ⟨z,inv,returned,_,tag,_,_⟩ := out.pop
  obtain ⟨rfl,finish⟩ := endLine inv returned tag
  exact ⟨⟨k,n,a,e⟩,as ++ bs,z,.mk lexed target sep body ha he,fresh,cap,live,name,kind,
    .mk left right,by simpa only [List.append_assoc] using inv,finish⟩

end FormLang.Stage2.TermParserGuest.Grammar
