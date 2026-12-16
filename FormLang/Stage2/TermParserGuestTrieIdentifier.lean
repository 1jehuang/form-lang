import FormLang.Stage2.TermParserGuestTrieLetter
import FormLang.Stage2.TermParserGuestTrieClassify

/-!
# Slot 10 identifier cut

`identifier_run` is forward execution from physical text and trie data. It
also covers rejected reserved suffixes. `identifier` additionally uses the
actual successful guest continuation to exclude that rejection. In either
case the first non-identifier byte is lookahead, not part of the token.
-/
namespace FormLang.Stage2.TermParserGuest
open SelfHost SelfHost.Stage1
open TermSource (Bytes Tag letter initial classify nextPiece)

structure Identified (s t : St) (a b : Table) (c : Nat) (cs : Bytes) (out : Tag) (rest : Bytes) : Prop where
  piece : TermSource.Piece c cs out rest
  word : ∃ w, cs = w ++ rest ∧ TermSource.Run w rest ∧ classify (c :: w) = some out
  pc : t.regs R.pc = s.regs R.pc + ((c :: cs).length - rest.length)
  tag : t.regs R.tag = tagCode out
  arg : Arg b out (t.regs R.val)
  tok : t.regs R.tok = s.regs R.tok
  globals : t.regs R.globals = s.regs R.globals
  spaced : t.regs R.spaced = s.regs R.spaced
  budget : t.regs R.budget = s.regs R.budget
  heap : t.regs R.heap ≤ 4700004 + 4*(t.regs R.pc - 524288)
  growth : s.regs R.heap ≤ t.regs R.heap ∧
    t.regs R.heap ≤ s.regs R.heap + 4*((c :: cs).length - rest.length)
  trie : Trie t.mem (t.regs R.heap) b
  ext : Extends a b
  frame : ∀ i, i < 4700000 ∨ 8000000 ≤ i → t.mem i = s.mem i
  interned : ∀ w, cs = w ++ rest → b.valid (c :: w) ∧
    Trie.Footprint a b [] (c :: w) s.mem t.mem (s.regs R.heap) (t.regs R.heap)
  payload : ∀ w, cs = w ++ rest → t.regs R.val = Trie.operand (b.addr (c :: w)) out

variable {s t u : St} {a b : Table} {c : Nat} {cs rest w : Bytes} {tag : Tag}

theorem Identified.noQuote (x : Identified s t a b c cs tag rest) (i : Nat) : tag ≠ .reflect i := by
  intro eq
  obtain ⟨_,_,_,found⟩ := x.word
  exact TermSource.classify_no_reflect (found.trans (congrArg some eq))

/-- Identifier argument identity remains true even after further interning. -/
theorem Identified.identity {name : Bytes} (x : Identified s t a b c cs (.ident name) rest)
    {d : Table} (later : Extends b d) : d.valid name ∧ t.regs R.val = d.addr name := by
  obtain ⟨valid,addr⟩ := x.arg
  exact ⟨(later valid).1,addr.trans (later valid).2.symm⟩

/-- In particular, a spelling already seen as a prefix of a longer name
does not write any words when subsequently scanned on its own. -/
theorem Identified.reused (x : Identified s t a b c cs tag rest)
    (trie : Trie s.mem (s.regs R.heap) a) (split : cs = w ++ rest) (old : a.valid (c :: w)) :
    t.regs R.heap = s.regs R.heap ∧ b = a ∧ t.mem = s.mem := by
  have cost := (x.interned w split).2
  have live : a.addr ([] ++ (c :: w)) ≠ 0 := by
    have := a.bounds old; simp; omega
  have same := cost.delta
  rw [Trie.missing_zero trie live,Nat.mul_zero,Nat.add_zero] at same
  exact ⟨same,cost.reuse same⟩

private theorem maximal (cs : Bytes) : TermSource.Run (cs.takeWhile letter) (cs.dropWhile letter) := by
  refine ⟨List.all_eq_true.mp List.all_takeWhile,?_⟩
  have h := List.head?_dropWhile_not letter cs
  generalize (cs.dropWhile letter).head? = hd at h ⊢
  cases hd <;> exact h

private theorem lookahead {m : Mem} {p : Nat} (word : TermSource.Run w rest)
    (data : At m p ((w ++ rest) ++ [0])) : ∃ stop, At m p (w ++ [stop]) ∧ letter stop = false := by
  rw [List.append_assoc,At_append] at data
  have h := word.boundary
  cases rest with
  | nil => exact ⟨0,At_append.mpr data,rfl⟩
  | cons d ds =>
    exact ⟨d,At_append.mpr ⟨data.1,At_cons.mpr ⟨(At_cons.mp data.2).1,At_nil _ _⟩⟩,h⟩

private def beginName (s : St) :=
  setReg (setReg (setReg s R.start (s.regs R.pc)) R.val 4700000) R.key 0

private theorem word_run (trie : Trie s.mem (s.regs R.heap) a)
    (heap : s.regs R.heap ≤ 4700004 + 4*(s.regs R.pc - 524288))
    (pc : 524288 ≤ s.regs R.pc) (cap : s.regs R.budget ≤ 786432)
    (hi : s.regs R.pc + (c :: (w ++ rest)).length ≤ 524288 + s.regs R.budget)
    (ch : s.regs R.ch = c) (start : initial c = true) (word : TermSource.Run w rest)
    (data : At s.mem (s.regs R.pc) ((c :: (w ++ rest)) ++ [0])) :
    (classify (c :: w) = none ∧ ∃ t, Run B.identifier s B.invalid t ∧ Trie.Outside s.mem t.mem) ∨
    ∃ t b tag, Run B.identifier s B.emit_token t ∧ Identified s t a b c (w ++ rest) tag rest := by
  rw [List.length_cons,List.length_append] at hi
  obtain ⟨stop,input,bound⟩ := lookahead word (At_cons.mp data).2
  have init : Run B.identifier s B.letter (beginName s) := .assign (.assign (.assign (.label .refl)))
  have root : a.addr [] ≠ 0 := by rw [trie.root]; decide
  have room : s.regs R.heap + 4*(w.length+1) ≤ 8000000 := by omega
  have enough : s.regs R.pc + (w.length+1) ≤ 524288 + s.regs R.budget := by omega
  obtain ⟨x,b,path,done,cost⟩ := Trie.letters (s := beginName s) trie room cap enough root
    trie.root.symm rfl ch input word.all bound
  have pos : x.regs R.pc = s.regs R.pc + (w.length+1) := done.pc
  have origin : x.regs R.start = s.regs R.pc := done.start
  have frame : Trie.Outside s.mem x.mem := done.frame
  have bytes : At x.mem (x.regs R.start) (c :: w) := by
    rw [origin]
    have orig : At s.mem (s.regs R.pc) (c :: w) :=
      At_cons.mpr ⟨(At_cons.mp data).1,(At_append.mp input).1⟩
    exact At_frame orig fun i _ high => frame i (.inl (by rw [List.length_cons] at high; omega))
  have all : ∀ d ∈ c :: w, letter d = true := by
    intro d hd
    rcases List.mem_cons.mp hd with rfl | mem
    · simp [letter,start]
    exact word.all _ mem
  have result := Trie.classify_run (w := c :: w) done.valid done.val done.key
    (by rw [origin]; exact pos) bytes all
  cases eq : classify (c :: w) with
  | none =>
    rw [eq] at result
    obtain ⟨t,reject,same⟩ := result
    exact .inl ⟨rfl,t,init.trans (path.trans reject),by rw [same]; exact frame⟩
  | some tag =>
    rw [eq] at result
    obtain ⟨t,emit,marked⟩ := result
    have size : (c :: (w ++ rest)).length - rest.length = w.length + 1 := by
      rw [List.length_cons,List.length_append]; omega
    have growth : s.regs R.heap ≤ x.regs R.heap ∧ x.regs R.heap ≤ s.regs R.heap + 4*(w.length+1) :=
      done.heap
    have keep := done.saved.trans marked.saved
    refine .inr ⟨t,b,tag,init.trans (path.trans emit),.word start word eq,⟨w,rfl,word,eq⟩,
      ?_,marked.code,marked.arg,keep.tok,keep.globals,keep.spaced,keep.budget,?_,?_,?_,done.ext,?_,?_,?_⟩
    · rw [size,marked.pc,pos]
    · rw [marked.heap,marked.pc,pos]; omega
    · rw [size,marked.heap]; exact growth
    · rw [marked.mem,marked.heap]; exact done.trie
    · rw [marked.mem]; exact frame
    · intro v split
      rw [← List.append_inj_left' split rfl,marked.mem,marked.heap]
      exact ⟨done.valid,cost⟩
    · intro v split
      rw [← List.append_inj_left' split rfl,marked.payload,done.val]
      rfl

/-- Forward from the actual bytes, without a lexical correctness premise. -/
theorem identifier_run (trie : Trie s.mem (s.regs R.heap) a)
    (heap : s.regs R.heap ≤ 4700004 + 4*(s.regs R.pc - 524288))
    (pc : 524288 ≤ s.regs R.pc) (cap : s.regs R.budget ≤ 786432)
    (hi : s.regs R.pc + (c :: cs).length ≤ 524288 + s.regs R.budget)
    (ch : s.regs R.ch = c) (start : initial c = true)
    (data : At s.mem (s.regs R.pc) ((c :: cs) ++ [0])) :
    (nextPiece c cs = none ∧ ∃ t, Run B.identifier s B.invalid t ∧ Trie.Outside s.mem t.mem) ∨
    ∃ t b tag rest, Run B.identifier s B.emit_token t ∧ Identified s t a b c cs tag rest := by
  have split : cs.takeWhile letter ++ cs.dropWhile letter = cs := List.takeWhile_append_dropWhile
  rw [← split] at hi data
  rcases word_run trie heap pc cap hi ch start (maximal cs) data with
    ⟨none,fail⟩ | ⟨t,b,tag,path,done⟩
  · exact .inl ⟨by simp [nextPiece,start,none],fail⟩
  rw [split] at done
  exact .inr ⟨t,b,tag,_,path,done⟩

/-- Successful-execution API for the lexer. Only the actual continuation
and the still-nonzero error word rule out the `invalid` exit. -/
theorem identifier (ok : Success B.identifier s u) (trie : Trie s.mem (s.regs R.heap) a)
    (heap : s.regs R.heap ≤ 4700004 + 4*(s.regs R.pc - 524288))
    (pc : 524288 ≤ s.regs R.pc) (cap : s.regs R.budget ≤ 786432)
    (hi : s.regs R.pc + (c :: cs).length ≤ 524288 + s.regs R.budget) (status : s.mem 524286 ≠ 0)
    (ch : s.regs R.ch = c) (start : initial c = true)
    (data : At s.mem (s.regs R.pc) ((c :: cs) ++ [0])) :
    ∃ t b tag rest, Run B.identifier s B.emit_token t ∧ Identified s t a b c cs tag rest := by
  rcases identifier_run trie heap pc cap hi ch start data with ⟨_,t,path,frame⟩ | good
  · exact ((ok.after path).invalid (by rw [frame _ (.inl (by decide))]; exact status)).elim
  exact good

end FormLang.Stage2.TermParserGuest
