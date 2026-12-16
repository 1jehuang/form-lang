import FormLang.Stage2.LogicParserGuestLetter

/-! Maximal identifier runs, including the special `generalize` branch.
Spelling equality and keyword tests remain separate statements: the key
register freezes at nine bytes, but the actual trie walk never truncates. -/
namespace FormLang.Stage2.LogicParserGuest
open SelfHost SelfHost.Stage1
open LogicSource (Bytes Identifier initial letter base128 keywordKey)

variable {s t : St} {f a : Names} {c stop : Nat} {pre ds w : Bytes}

private structure Letters (s t : St) (a g : Names) (w : Bytes) (n : Nat) : Prop where
  pool : Pool t.mem (t.regs R.heap) g a
  frame : Below s.mem t.mem
  heap : t.regs R.heap ≤ s.regs R.heap + 5*n
  pc : t.regs R.pc = s.regs R.pc + n
  tok : t.regs R.tok = s.regs R.tok
  start : t.regs R.start = s.regs R.start
  key : t.regs R.key = base128 (w.take 9)
  live : g w.reverse ≠ 0
  name : t.regs R.name = g w.reverse

private theorem letters (pool : Pool s.mem (s.regs R.heap) f a)
    (room : s.regs R.heap + 5 * (ds.length+1) ≤ 4310720)
    (lo : 524288 ≤ s.regs R.pc) (hi : s.regs R.pc + (ds.length+1) ≤ 786432)
    (pc : s.regs R.pc = s.regs R.start + pre.length)
    (key : s.regs R.key = base128 (pre.take 9)) (ch : s.regs R.ch = c)
    (l : Link f pre.reverse (s.regs R.p)) (first : s.regs R.p = 5000 ∨ s.regs R.p = f pre.reverse + 2)
    (input : At s.mem (s.regs R.pc+1) (ds ++ [stop]))
    (all : ∀ d ∈ ds, letter d = true) (endRun : letter stop = false) :
    ∃ t g, Run B.letter s B.keyword t ∧ Letters s t a g (pre ++ c :: ds) (ds.length+1) := by
  induction ds generalizing pre s f c with
  | nil =>
    obtain ⟨t,g,path,d⟩ := letter_step pool room lo hi pc key ch l first
    rw [(At_cons.mp input).1,endRun] at path
    exact ⟨t,g,path,d.pool,d.frame,d.heap,d.pc,d.tok,d.start,d.key,d.live,d.name⟩
  | cons x xs ih =>
    rw [List.length_cons] at room hi
    obtain ⟨t,g,path,d⟩ := letter_step pool (by omega) lo (by omega) pc key ch l first
    obtain ⟨read,tail⟩ := At_cons.mp input
    rw [read,ite_eq_left (all x (.head _))] at path
    have next := d.pc
    have heap := d.heap
    have more : At t.mem (t.regs R.pc + 1) (xs ++ [stop]) := by
      rw [next]
      exact At_frame tail fun i low high => d.frame i (by omega) (by simp at high; omega)
    have ptr := d.link.trans (congrArg (· + 2) d.name)
    obtain ⟨u,k,rest,done⟩ := ih (pre := pre ++ [c]) d.pool (by omega) (by omega) (by omega)
      (by rw [d.start,next,pc]; simp [Nat.add_assoc]) d.key (d.ch.trans read)
      (by rw [ptr]; exact .child d.live) (.inr ptr) more (fun _ h => all _ (.tail _ h))
    rw [List.append_assoc,List.singleton_append] at done
    refine ⟨u,k,path.trans rest,done.pool,Below.trans d.frame done.frame,
      ?_,?_,done.tok.trans d.tok,done.start.trans d.start,done.key,done.live,done.name⟩
    · have := done.heap; rw [List.length_cons]; omega
    · rw [done.pc,next,List.length_cons]; omega

private structure Keyed (s t : St) (w : Bytes) : Prop where
  key : t.regs R.key = keywordKey w
  pc : t.regs R.pc = s.regs R.pc
  tok : t.regs R.tok = s.regs R.tok
  heap : t.regs R.heap = s.regs R.heap
  name : t.regs R.name = s.regs R.name
  mem : t.mem = s.mem

private theorem keyed (s : St) (w : Bytes) (k : Nat) (eq : keywordKey w = k) :
    Keyed s (setReg s R.key k) w := ⟨eq.symm,rfl,rfl,rfl,rfl,rfl⟩

private theorem keyword (pc : s.regs R.pc = s.regs R.start + w.length)
    (key : s.regs R.key = base128 (w.take 9)) (input : At s.mem (s.regs R.start) w) :
    ∃ t, Run B.keyword s B.emit_name t ∧ Keyed s t w := by
  by_cases short : s.regs R.pc ≤ s.regs R.start + 9
  · refine ⟨s,.yes (decide_eq_true short) .refl,?_,rfl,rfl,rfl,rfl,rfl⟩
    rw [keywordKey,ite_eq_left (show w.length ≤ 9 by omega),key,List.take_of_length_le (by omega)]
  have long : ¬w.length ≤ 9 := by omega
  have other : Run B.other_name s B.emit_name (setReg s R.key 0) := .assign (.label .refl)
  by_cases ten : s.regs R.pc = s.regs R.start + 10
  · have len : w.length = 10 := by omega
    have h : 9 < w.length := by omega
    have last : w[9]? = some (s.mem (s.regs R.pc-1)) := by
      rw [List.getElem?_eq_getElem h,show s.regs R.pc-1 = s.regs R.start+9 by omega,input 9 h]
    have cond : keywordKey w = if s.regs R.key = 7479277417458775290 ∧
        s.mem (s.regs R.pc-1) = 101 then 1 else 0 := by
      rw [keywordKey,ite_eq_right long]
      simp only [len,last,Option.some.injEq,true_and,key]
    by_cases k : s.regs R.key ≠ 7479277417458775290
    · exact ⟨_,.no (decide_eq_false short) (.no (decide_eq_false (Decidable.not_not.mpr ten))
        (.yes (decide_eq_true k) other)),keyed s w 0 (by rw [cond,ite_eq_right (fun eq => k eq.1)])⟩
    have matchKey := Decidable.not_not.mp k
    by_cases e : s.mem (s.regs R.pc-1) ≠ 101
    · exact ⟨_,.no (decide_eq_false short) (.no (decide_eq_false (Decidable.not_not.mpr ten))
        (.no (decide_eq_false k) (.yes (decide_eq_true e) other))),
        keyed s w 0 (by rw [cond,ite_eq_right (fun eq => e eq.2)])⟩
    exact ⟨_,.no (decide_eq_false short) (.no (decide_eq_false (Decidable.not_not.mpr ten))
      (.no (decide_eq_false k) (.no (decide_eq_false e) (.assign (.jump .refl))))),
      keyed s w 1 (by rw [cond,ite_eq_left ⟨matchKey,Decidable.not_not.mp e⟩])⟩
  exact ⟨_,.no (decide_eq_false short) (.yes (decide_eq_true ten) other),
    keyed s w 0 (by simp [keywordKey,long,show w.length ≠ 10 by omega])⟩

private def emitName (s : St) : St :=
  let m := mark s.mem (s.regs R.name) (s.regs R.key)
  setReg {s with mem := Isa.upd m (s.regs R.tok) (s.regs R.name)} R.tok (s.regs R.tok + 1)

private theorem emit_name (s : St) : Run B.emit_name s B.lex (emitName s) :=
  .store (.store (.store (.assign (.jump .refl))))

private def beginName (s : St) := setReg (setReg (setReg s R.start (s.regs R.pc)) R.key 0) R.p 5000

/-- Consume exactly the identifier, leaving the lookahead untouched. All
fields needed by the tactic and formula passes follow from this execution. -/
theorem identifier (r : Ready s a) (ch : s.regs R.ch = c)
    (data : At s.mem (s.regs R.pc) ((c :: ds) ++ [stop]))
    (hi : s.regs R.pc + (ds.length+1) ≤ 786432) (start : initial c = true)
    (all : ∀ d ∈ ds, letter d = true) (endRun : letter stop = false) :
    ∃ t b, Run B.identifier s B.lex t ∧ Moved s t a b (ds.length+1) [.good (.name (c :: ds))] := by
  obtain ⟨f,pool⟩ := r.pool
  have first : Run B.identifier s B.letter (beginName s) := .assign (.assign (.assign (.label .refl)))
  have room : s.regs R.heap + 5 * (ds.length+1) ≤ 4310720 := by have := r.space; omega
  obtain ⟨t,g,run,d⟩ := letters (s := beginName s) (pre := []) pool room r.pc hi rfl rfl ch
    .root (.inl rfl) (At_cons.mp data).2 all endRun
  have low := r.pc
  have pc : t.regs R.pc = s.regs R.pc + (ds.length+1) := d.pc
  have input : At t.mem (t.regs R.start) (c :: ds) := by
    rw [d.start]
    change At t.mem (s.regs R.pc) (c :: ds)
    exact At_frame (At_append.mp data).1 fun i lo hi' => d.frame i (by omega)
      (by rw [List.length_cons] at hi'; omega)
  obtain ⟨u,last,k⟩ := keyword (w := c :: ds) (s := t) (by rw [d.start]; exact pc) d.key input
  have live : g (c :: ds).reverse ≠ 0 := d.live
  have id : Identifier (c :: ds) := ⟨c,ds,rfl,start,all⟩
  obtain ⟨good,ext,keep,nz,word⟩ := d.pool.mark id live
  let b := put a (c :: ds) (g (c :: ds).reverse)
  have tok : u.regs R.tok = s.regs R.tok := k.tok.trans d.tok
  refine ⟨emitName u,b,first.trans (run.trans (last.trans (emit_name u))),
    r.emit (f := g) (by omega) (by omega) (k.pc.trans pc) (congrArg (·+1) tok) ?_ ?_
      (Below.trans d.frame keep) ?_ ext nz⟩
  · change u.regs R.heap ≤ _
    rw [k.heap]; exact d.heap
  · change Pool _ (u.regs R.heap) _ _
    rw [k.heap]; exact good
  · change Isa.upd (mark u.mem (u.regs R.name) (u.regs R.key)) (u.regs R.tok) (u.regs R.name) = _
    rw [k.mem,k.name,k.key,tok,d.name]; exact congrArg (Isa.upd _ _) word.symm

end FormLang.Stage2.LogicParserGuest
