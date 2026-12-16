import FormLang.Stage2.TermParserGuestTrieHeap
import FormLang.Stage2.TermParserGuestTrieKey

/-! The actual `letter` loop. Its two pieces of state are intentionally
separate: `key` is a modular register, while `val` identifies the complete
spelling, including all characters of words too long for keyword tests. -/
namespace FormLang.Stage2.TermParserGuest.Trie
open SelfHost SelfHost.Stage1
open TermSource (Bytes letter digit)

variable {s t u : St} {a b d : Table} {pre w v ds : Bytes} {c stop n k : Nat}

private def twice (s : St) := setReg s R.key ((s.regs R.key + s.regs R.key) % 2^64)

private def grow (s : St) :=
  let x := twice (twice (twice (twice (twice (twice s)))))
  setReg x R.key ((x.regs R.key + x.regs R.key + s.regs R.ch) % 2^64)

private theorem grow_key (key : s.regs R.key = radix pre % 2^64) :
    (grow s).regs R.key = radix (pre ++ [s.regs R.ch]) % 2^64 := by
  have step (t : St) : (twice t).regs R.key = 2 * t.regs R.key % 2^64 := by
    rw [Nat.two_mul]; rfl
  let x := twice (twice (twice (twice (twice (twice s)))))
  change (x.regs R.key + x.regs R.key + s.regs R.ch) % 2^64 = _
  rw [← Nat.mod_add_mod,← Nat.two_mul,radix_snoc]
  simp only [x,step,key,Nat.mul_mod_mod,Nat.mod_add_mod]
  congr 1; omega

private theorem letter_entry (lt : s.regs R.pc < 524288 + s.regs R.budget) :
    Run B.letter s B.find_child (setReg (grow s) R.slot (s.mem (s.regs R.val))) :=
  .no (decide_eq_false (Nat.not_le.mpr lt)) (.assign (.assign (.assign (.assign (.assign
    (.assign (.assign (.assign (.label .refl)))))))))

private def advance (s : St) : St :=
  let t := setReg (setReg s R.val (s.regs R.slot)) R.pc (s.regs R.pc + 1)
  setReg t R.ch (s.mem (s.regs R.pc + 1))

private theorem continuation (s : St) :
    Run (B.child.drop 3) s (if letter (s.regs R.ch) then B.letter else B.classify) s := by
  have yes (h : s.regs R.ch = 95 ∨ (48 ≤ s.regs R.ch ∧ s.regs R.ch ≤ 57) ∨
      (65 ≤ s.regs R.ch ∧ s.regs R.ch ≤ 90) ∨ (97 ≤ s.regs R.ch ∧ s.regs R.ch ≤ 122)) :
      letter (s.regs R.ch) = true := by simp [letter,TermSource.initial,digit]; omega
  have no (h : s.regs R.ch ≠ 95) (v : s.regs R.ch < 48 ∨
      (57 < s.regs R.ch ∧ s.regs R.ch < 65) ∨ (90 < s.regs R.ch ∧ s.regs R.ch < 97) ∨
      122 < s.regs R.ch) : letter (s.regs R.ch) = false := by simp [letter,TermSource.initial,digit]; omega
  by_cases h : s.regs R.ch = 95
  · rw [ite_eq_left (yes (.inl h))]; exact .yes (decide_eq_true h) .refl
  refine .no (decide_eq_false h) ?_
  by_cases lo : s.regs R.ch < 48
  · rw [no h (.inl lo)]; exact .yes (decide_eq_true lo) .refl
  refine .no (decide_eq_false lo) ?_
  by_cases num : s.regs R.ch ≤ 57
  · rw [ite_eq_left (yes (by omega))]; exact .yes (decide_eq_true num) .refl
  refine .no (decide_eq_false num) ?_
  by_cases low : s.regs R.ch < 65
  · rw [no h (by omega)]; exact .yes (decide_eq_true low) .refl
  refine .no (decide_eq_false low) ?_
  by_cases cap : s.regs R.ch ≤ 90
  · rw [ite_eq_left (yes (by omega))]; exact .yes (decide_eq_true cap) .refl
  refine .no (decide_eq_false cap) ?_
  by_cases gap : s.regs R.ch < 97
  · rw [no h (by omega)]; exact .yes (decide_eq_true gap) .refl
  refine .no (decide_eq_false gap) ?_
  by_cases lower : s.regs R.ch ≤ 122
  · rw [ite_eq_left (yes (by omega))]; exact .yes (decide_eq_true lower) .refl
  rw [no h (by omega)]; exact .no (decide_eq_false lower) (.label .refl)

private theorem child (s : St) : Run B.child s
    (if letter (s.mem (s.regs R.pc + 1)) then B.letter else B.classify) (advance s) :=
  .assign (.assign (.assign (continuation (advance s))))

structure Walked (s t : St) (a b : Table) (w : Bytes) (n : Nat) : Prop where
  trie : Trie t.mem (t.regs R.heap) b
  ext : Extends a b
  valid : b.valid w
  val : t.regs R.val = b.addr w
  saved : Saved s t
  frame : Outside s.mem t.mem
  pc : t.regs R.pc = s.regs R.pc + n
  start : t.regs R.start = s.regs R.start
  key : t.regs R.key = radix w % 2^64
  heap : s.regs R.heap ≤ t.regs R.heap ∧ t.regs R.heap ≤ s.regs R.heap + 4*n

private theorem Walked.trans (x : Walked s t a b w n) (y : Walked t u b d v k) :
    Walked s u a d v (n+k) := by
  have := x.heap
  have := y.heap
  refine ⟨y.trie,Extends.trans x.ext y.ext,y.valid,y.val,x.saved.trans y.saved,x.frame.trans y.frame,?_,
    y.start.trans x.start,y.key,by omega⟩
  rw [y.pc,x.pc,Nat.add_assoc]

private theorem one (trie : Trie s.mem (s.regs R.heap) a) (room : s.regs R.heap + 4 ≤ 8000000)
    (cap : s.regs R.budget ≤ 786432) (lt : s.regs R.pc < 524288 + s.regs R.budget)
    (live : a.addr pre ≠ 0) (val : s.regs R.val = a.addr pre)
    (key : s.regs R.key = radix pre % 2^64) (ch : s.regs R.ch = c) :
    ∃ t b, Run B.letter s (if letter (s.mem (s.regs R.pc+1)) then B.letter else B.classify) t ∧
      t.regs R.ch = s.mem (s.regs R.pc+1) ∧ Walked s t a b (pre ++ [c]) 1 ∧
      Footprint a b pre [c] s.mem t.mem (s.regs R.heap) (t.regs R.heap) := by
  subst c
  obtain ⟨t,b,find,done⟩ := lookup (s := grow s) trie room live val
  have pc : t.regs R.pc = s.regs R.pc := done.pc
  have read : t.mem (t.regs R.pc + 1) = s.mem (s.regs R.pc + 1) := by
    rw [pc]; exact done.frame _ (.inl (by omega))
  have move := child t
  rw [read] at move
  exact ⟨advance t,b,(letter_entry lt).trans (find.trans move),read,⟨done.trie,done.ext,
    done.valid,done.slot,⟨done.saved.tok,done.saved.globals,done.saved.spaced,done.saved.budget⟩,
    done.frame,congrArg (· + 1) pc,done.start,done.key.trans (grow_key key),done.heap⟩,done.footprint⟩

/-- Nonempty run, stopped by the first non-letter at `stop`. Neither the
lookahead nor the heap beyond the fresh records is consumed. -/
theorem letters (trie : Trie s.mem (s.regs R.heap) a)
    (room : s.regs R.heap + 4*(ds.length+1) ≤ 8000000) (cap : s.regs R.budget ≤ 786432)
    (hi : s.regs R.pc + (ds.length+1) ≤ 524288 + s.regs R.budget)
    (live : a.addr pre ≠ 0) (val : s.regs R.val = a.addr pre)
    (key : s.regs R.key = radix pre % 2^64) (ch : s.regs R.ch = c)
    (input : At s.mem (s.regs R.pc+1) (ds ++ [stop]))
    (all : ∀ x ∈ ds, letter x = true) (endRun : letter stop = false) :
    ∃ t b, Run B.letter s B.classify t ∧ Walked s t a b (pre ++ c :: ds) (ds.length+1) ∧
      Footprint a b pre (c :: ds) s.mem t.mem (s.regs R.heap) (t.regs R.heap) := by
  induction ds generalizing s a pre c with
  | nil =>
    obtain ⟨t,b,path,_,done⟩ := one trie room cap hi live val key ch
    rw [(At_cons.mp input).1,endRun] at path
    exact ⟨t,b,path,done⟩
  | cons x xs ih =>
    rw [List.length_cons] at room hi
    obtain ⟨t,b,path,read,done,cost⟩ := one trie (by omega) cap (by omega) live val key ch
    obtain ⟨head,tail⟩ := At_cons.mp input
    rw [head,ite_eq_left (all x (.head _))] at path
    have next := done.pc
    have := done.heap
    have := done.saved.budget
    have more : At t.mem (t.regs R.pc+1) (xs ++ [stop]) := by
      rw [next]
      exact At_frame tail fun i _ high => done.frame i (.inl (by simp at high; omega))
    have := b.bounds done.valid
    obtain ⟨u,d,rest,after,tailCost⟩ := ih done.trie (by omega) (by omega) (by omega) (by omega)
      done.val done.key (read.trans head) more (fun _ h => all _ (.tail _ h))
    have total := done.trans after
    rw [List.append_assoc,List.singleton_append,Nat.add_comm 1] at total
    exact ⟨u,d,path.trans rest,total,cost.cons tailCost⟩

end FormLang.Stage2.TermParserGuest.Trie
