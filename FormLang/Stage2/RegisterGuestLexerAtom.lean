import FormLang.Stage2.RegisterGuestLexerSegment
import FormLang.Stage2.RegisterGuestLexerClassify
import FormLang.Stage2.RegisterGuestLexerNumber

/-! Three token-producing paths converge at `token`. A name is a nonzero
trie address, a numeral stores tag 1 *and* a value, and a symbol uses its
ASCII tag. Only the shared tail writes the gap and advances the cursor. -/
namespace FormLang.Stage2.RegisterGuest.Lexer
open SelfHost SelfHost.Stage1 NamedParse

variable {Inv : Invariant} {d : Dict} {s : St} {g : Bool} {x cs : Bytes} {c v stop : Nat}

private theorem name_token (hit : s.regs R.name = d x) :
    Run B.name_token s B.scan (put s d (.name x)) := by
  refine Run.store ?_
  change Run _ (store s (s.regs R.cursor) (s.regs R.name)) _ _
  rw [hit]
  exact Run.jump (l := .token) (Run.store (Run.assign (Run.assign (Run.jump (l := .scan) Run.refl))))

private theorem literal_token (d : Dict) (hit : s.regs R.val = v) :
    Run B.literal s B.scan (put s d (.lit v)) := by
  refine Run.store (Run.store ?_)
  change Run _ (store (store s (s.regs R.cursor) 1) (s.regs R.cursor+2) (s.regs R.val)) _ _
  rw [hit]
  exact Run.label (Run.store (Run.assign (Run.assign (Run.jump (l := .scan) Run.refl))))

def bump (s : St) := setReg s R.p (s.regs R.p+1)

theorem symbol_token (s : St) (d : Dict) :
    Run B.symbol s B.scan (put (bump s) d (.sym (s.regs R.ch))) :=
  Run.store (Run.assign (Run.jump (l := .token)
    (Run.store (Run.assign (Run.assign (Run.jump (l := .scan) Run.refl))))))

theorem name (trie : TrieCut Inv) (inv : Inv d (s.regs R.heap) s.mem)
    (id : Identifier x) (last : ¬Part stop) (data : At s.mem (s.regs R.p) (x ++ [stop]))
    (input : s.regs R.p + x.length < 5050 ∨ 5050 < s.regs R.p ∧ s.regs R.p + x.length < 2000000)
    (floor : 5050 < s.regs R.cursor) (room : s.regs R.cursor + 3 ≤ 2000000)
    (gap : s.regs R.gap = g.toNat) :
    ∃ e t, Atom Inv d e s t x.length (.name x,g) := by
  obtain ⟨e,u,run,next,post⟩ := trie.intern inv id last data input
  have pos : 0 < x.length := by cases x <;> simp_all only [Identifier,List.length_cons,Nat.succ_pos]
  have cur := post.cursor
  refine ⟨e,put u e (.name x),?_,run.trans (name_token post.name),
    put_inv trie _ next (by omega) (by omega),rfl,post.start⟩
  exact put_segment floor pos post.present post.keep
    (fun i lt ne => post.same i (by omega) ne) cur post.p post.growth (post.gap.trans gap)

theorem literal (trie : TrieCut Inv) (inv : Inv d (s.regs R.heap) s.mem)
    (valid : Decimal (c :: cs) v) (last : ¬Digit stop)
    (data : At s.mem (s.regs R.p) ((c :: cs) ++ [stop]))
    (floor : 5050 < s.regs R.cursor) (room : s.regs R.cursor + 3 ≤ 2000000)
    (gap : s.regs R.gap = g.toNat) : ∃ t, Atom Inv d d s t (c :: cs).length (.lit v,g) := by
  have start := Classify.number (s := s) (At_cons.mp data).1 (valid.2.2.1 _ (.head _))
  let a := setReg (setReg s R.link 5050) R.ch c
  obtain ⟨u,run,post⟩ := RegisterGuest.number (s := a) valid last data rfl
  have cur : u.regs R.cursor = s.regs R.cursor := post.cursor
  have same : u.mem = s.mem := post.mem
  have heap : u.regs R.heap = s.regs R.heap := post.heap
  have next : Inv d (u.regs R.heap) u.mem := by rwa [heap,same]
  refine ⟨put u d (.lit v),?_,start.trans (run.trans (literal_token d post.val)),
    put_inv trie _ next (by omega) (by omega),rfl,post.start⟩
  exact put_segment floor (by simp) valid.2.2.2.1 (.refl _) (fun i _ _ => congrFun same i)
    cur post.p (by omega) (post.gap.trans gap)

private theorem symbol_path (ch : s.regs R.ch = c) (sym : Symbol c) : Run B.punctuation s B.symbol s := by
  have big : 32 < s.regs R.ch := ch.symm ▸ sym.1
  refine Run.no (decide_eq_false (show s.regs R.ch ≠ 0 by omega)) ?_
  refine Run.no (decide_eq_false (show s.regs R.ch ≠ 35 by rw [ch]; exact sym.2.1)) ?_
  refine Run.no (decide_eq_false (show s.regs R.ch ≠ 10 by omega)) ?_
  refine Run.no (decide_eq_false (show s.regs R.ch ≠ 13 by omega)) ?_
  exact Run.yes (l := .symbol) (decide_eq_true big) Run.refl

theorem symbol (trie : TrieCut Inv) (inv : Inv d (s.regs R.heap) s.mem)
    (sym : Symbol c) (small : c ≤ 127) (read : s.mem (s.regs R.p) = c)
    (floor : 5050 < s.regs R.cursor) (room : s.regs R.cursor + 3 ≤ 2000000)
    (gap : s.regs R.gap = g.toNat) : ∃ t, Atom Inv d d s t 1 (.sym c,g) := by
  let a := setReg (setReg s R.link 5050) R.ch c
  have start := (Classify.punctuation read sym.2.2).trans (symbol_path (s := a) rfl sym)
  refine ⟨put (bump a) d (.sym c),?_,start.trans (symbol_token a d),
    put_inv (s := bump a) trie _ inv floor room,rfl,rfl⟩
  exact put_segment (t := bump a) floor (by decide) ⟨sym.1,small⟩ (.refl _) (fun _ _ _ => rfl)
    rfl rfl (Nat.le_add_right _ _) gap

end FormLang.Stage2.RegisterGuest.Lexer
