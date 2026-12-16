import FormLang.Stage2.TermParserGuestGrammarReturn

/-!
The four atom branches. Ordinary names traverse the real scope cells and
consult the declaration table only on a complete miss. A parenthesis saves
both sides of an in-progress application. Only tag 12 invokes the cut.
-/
namespace FormLang.Stage2.TermParserGuest.Grammar
open TermSource SelfHost.Stage1

variable {c : Context} {ks : Stack} {l : Scope} {ws : Bytes} {ts : Tape} {s u : St}
  {b : Bool} {name : Bytes}

def Atom (c : Context) (ks : Stack) (l : Scope) (ws : Bytes) (ts : Tape) (s u : St) :=
  ∃ e tail xs t, Reads .atom ts e tail ∧ Emits (TermQuote.expand c.e.snap) c.g l e xs ∧
    Inv c ks l (ws ++ xs) tail t ∧ Success B.after_atom t u ∧ t.regs R.tmp = e.depth ∧
    t.regs R.peak = s.regs R.peak ∧ t.regs R.app = s.regs R.app ∧
    t.regs R.n ≤ max (s.regs R.n + 1) c.e.mode.limit

private theorem write {t : St} {a : Tag} {e : Expr}
    (h : Inv c ks l ws (⟨a,b⟩ :: ts) s) (ok : Success B.write_atom t u)
    (same : Same s t) (peak : t.regs R.peak = s.regs R.peak) (app : t.regs R.app = s.regs R.app)
    (read : Reads .atom (⟨a,b⟩ :: ts) e ts) (depth : e.depth = 0)
    (code : Emits (TermQuote.expand c.e.snap) c.g l e [t.regs R.tag,t.regs R.val])
    (room : s.regs R.n ≤ 600000) : Atom c ks l ws (⟨a,b⟩ :: ts) s u := by
  let out := pair t (t.regs R.tag) (t.regs R.val)
  let r := setReg (advance out) R.tmp 0
  have path : Run B.write_atom t B.after_atom r :=
    .store (.store (.assign (.assign (.assign (.assign (.jump .refl))))))
  have post := ((h.same same).pair (t.regs R.tag) (t.regs R.val) (same.n.symm ▸ room)).next
  refine ⟨e,ts,_,r,read,code,post.same (by constructor <;> constructor <;> rfl),ok.after path,
    depth.symm,peak,app,?_⟩
  change t.regs R.n + 1 ≤ _
  rw [same.n]; exact Nat.le_max_left _ _

private theorem identifier (h : Inv c ks l ws (⟨.ident name,b⟩ :: ts) s)
    (ok : Success B.lookup (setReg (setReg s R.val (s.mem (s.regs R.tok+1))) R.slot (s.regs R.scope)) u)
    (room : s.regs R.n ≤ 600000) : Atom c ks l ws (⟨.ident name,b⟩ :: ts) s u := by
  let a := setReg s R.val (s.mem (s.regs R.tok+1))
  have live : c.e.tab.valid name ∧ s.mem (s.regs R.tok+1) = c.e.tab.addr name := h.input.arg
  have value : a.regs R.val = c.e.tab.addr name := live.2
  rw [h.scope] at ok
  have searched := lookup live.1 value h.locals ok
  cases hit : l.idxOf? (some name) with
  | some i =>
    rw [hit] at searched
    have first : First l (some name) i := List.idxOf?_eq_some_iff.mp hit
    have range := first.choose
    refine write h searched (by constructor <;> constructor <;> rfl) rfl rfl .ident rfl (.ident ?_) room
    change Resolves _ _ _ [1,s.regs R.scope - (top l - (i+1))]
    rw [h.scope, Nat.sub_sub_self (by unfold top; omega)]
    exact .bound first
  | none =>
    rw [hit] at searched
    let r := setReg a R.slot 20000
    let t := setReg (setReg r R.tag 2) R.val (s.mem (a.regs R.val+3))
    have ordinal : t.regs R.val = number c.g name := by
      change s.mem (a.regs R.val+3) = _
      rw [value,h.table live.1]
    by_cases bad : t.regs R.val = 0
    · exact False.elim (searched.after (q := B.unknown) (t := t)
        (.assign (.assign (.yes (decide_eq_true bad) .refl)))).unknown
    have global : Success B.write_atom t u := searched.after
      (.assign (.assign (.no (decide_eq_false bad) (.jump .refl))))
    refine write h global (by constructor <;> constructor <;> rfl) rfl rfl .ident rfl (.ident ?_) room
    change Resolves _ _ _ [2,t.regs R.val]
    rw [ordinal]
    unfold number at ordinal ⊢
    cases pos : c.g.idxOf? name with
    | none => rw [pos] at ordinal; exact False.elim (bad ordinal)
    | some i => exact .global (List.idxOf?_eq_none_iff.mp hit) (List.idxOf?_eq_some_iff.mp pos)

private def parenSlot (s : St) : Slot :=
  ⟨4,s.regs R.peak,s.regs R.app,s.mem (s.regs R.stack+3)⟩

private def parenStart (s : St) :=
  let p := s.regs R.stack
  advance (push (store (store (store s p 4) (p+1) (s.regs R.peak)) (p+2) (s.regs R.app)))

private theorem paren_push (h : Inv c ks l ws (⟨.lpar,b⟩ :: ts) s) (depth : sp ks ≤ 10516) :
    Inv c (parenSlot s :: ks) l ws ts (parenStart s) := by
  have p := ((h.cell (i := 0) 4 (by decide)).cell (i := 1) (s.regs R.peak) (by decide)).cell
    (i := 2) (s.regs R.app) (by decide)
  refine (p.push depth ?_).next
  constructor <;> simp [store,parenSlot]

private theorem paren (sub : TermsAt c u (ks.length+1)) (h : Inv c ks l ws (⟨.lpar,b⟩ :: ts) s)
    (ok : Success B.paren s u) (depth : sp ks ≤ 10516) (level : l.length ≤ ks.length)
    (room : s.regs R.n ≤ allowance c.e.mode ks + 257) : Atom c ks l ws (⟨.lpar,b⟩ :: ts) s u := by
  have path : Run B.paren s B.term_start (parenStart s) :=
    .store (.store (.store (.assign (.assign (.jump .refl)))))
  have enough : (parenStart s).regs R.n ≤ allowance c.e.mode (parenSlot s :: ks) := by
    change s.regs R.n ≤ _
    rw [allowance_next]; omega
  obtain ⟨e,tail,xs,t,read,code,ret⟩ :=
    sub rfl (by omega) enough (.term (paren_push h depth) (ok.after path))
  obtain ⟨r,inv,returned,slot,_,peak,n⟩ := ret.pop
  have close : Success B.paren_done r u := returned
  obtain ⟨eq,after⟩ := required close inv.dirty
  change r.mem (r.regs R.tok) = 41 at eq
  obtain ⟨gap,rest,rfl⟩ := inv.input.read eq
  let q := setReg (setReg (setReg (advance r) R.tmp (r.regs R.peak+1)) R.peak
    (r.mem (r.regs R.stack+1))) R.app (r.mem (r.regs R.stack+2))
  have done : Success B.after_atom q u := after.after (.assign (.assign (.assign (.assign (.label .refl)))))
  exact ⟨.paren e,rest,xs,q,.paren read,.paren code,inv.next.same (by constructor <;> constructor <;> rfl),
    done,congrArg (·+1) peak,slot.peak,slot.arg,Nat.le_trans n (Nat.le_max_right _ _)⟩

/-- A successful `atom` necessarily reaches `after_atom` with its grammar,
name resolution and emitted slice all established in that same state. -/
theorem atom (reflect : Reflect) (sub : TermsAt c u (ks.length+1)) (h : Inv c ks l ws ts s)
    (ok : Success B.atom s u) (depth : sp ks ≤ 10516) (level : l.length ≤ ks.length)
    (room : s.regs R.n ≤ allowance c.e.mode ks + 257) : Atom c ks l ws ts s u := by
  have safe := allowance_safe (mode := c.e.mode) (n := s.regs R.n) depth (by omega)
  by_cases lp : s.mem (s.regs R.tok) = 40
  · obtain ⟨gap,tail,rfl⟩ := h.input.read lp
    exact paren sub h (ok.after (.yes (decide_eq_true lp) .refl)) depth level room
  by_cases sort : s.mem (s.regs R.tok) = 2
  · obtain ⟨v,gap,tail,rfl⟩ := h.input.read sort
    let t := setReg (setReg s R.tag 0) R.val (s.mem (s.regs R.tok+1))
    have out : Success B.write_atom t u := ok.after
      (.no (decide_eq_false lp) (.yes (decide_eq_true sort) (.assign (.assign (.label .refl)))))
    refine write h out (by constructor <;> constructor <;> rfl) rfl rfl .sort rfl ?_ safe
    have value : t.regs R.val = v := h.input.arg
    rw [value]; exact .sort
  by_cases quote : s.mem (s.regs R.tok) = 12
  · obtain ⟨i,gap,tail,rfl⟩ := h.input.read quote
    have entry : Success B.reflect s u := ok.after
      (.no (decide_eq_false lp) (.no (decide_eq_false sort) (.yes (decide_eq_true quote) .refl)))
    obtain ⟨t,xs,done,post,r⟩ := h.reflect reflect entry
    exact ⟨_,_,_,t,.reflect,.reflect r.expanded,post,done,r.tmp,r.peak,r.app,
      Nat.le_trans (h.budget ▸ r.bound : t.regs R.n ≤ c.e.mode.limit) (Nat.le_max_right _ _)⟩
  have id : s.mem (s.regs R.tok) = 1 := by
    apply Classical.byContradiction
    intro bad
    exact (ok.after (q := B.invalid) (.no (decide_eq_false lp) (.no (decide_eq_false sort)
      (.no (decide_eq_false quote) (.yes (decide_eq_true bad) .refl))))).invalid h.dirty
  obtain ⟨name,gap,tail,rfl⟩ := h.input.read id
  exact identifier h (ok.after (.no (decide_eq_false lp) (.no (decide_eq_false sort)
    (.no (decide_eq_false quote) (.no (decide_eq_false (not_not_intro id))
      (.assign (.assign (.label .refl)))))))) safe

end FormLang.Stage2.TermParserGuest.Grammar
