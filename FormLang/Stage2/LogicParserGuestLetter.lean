import FormLang.Stage2.LogicParserGuestLookup
import FormLang.Stage2.LogicParserGuestMove

/-! One physical letter iteration, from `letter` back to `letter` or to
`keyword`. Name identity is by trie lookup even after register `key` has
stopped accumulating. -/
namespace FormLang.Stage2.LogicParserGuest
open LogicSource (Bytes base128 letter initial digit)

variable {s : St} {a f : Names} {pre : Bytes} {c : Nat}

private def twice (s : St) := setReg s R.key (s.regs R.key + s.regs R.key)

private def grow (s : St) :=
  let t := twice (twice (twice (twice (twice (twice s)))))
  setReg t R.key (t.regs R.key + t.regs R.key + s.regs R.ch)

private theorem grow_key (s : St) :
    (grow s).regs R.key = 128 * s.regs R.key + s.regs R.ch := by
  have step (t : St) : (twice t).regs R.key = 2 * t.regs R.key := by
    rw [Nat.two_mul]; rfl
  simp only [grow,setReg,↓reduceIte,step]
  omega

theorem take_snoc (n : Nat) (pre : Bytes) (c : Nat) :
    (pre ++ [c]).take n = if n ≤ pre.length then pre.take n else pre ++ [c] := by
  split
  · exact List.take_append_of_le_length ‹_›
  · rw [List.take_of_length_le (by simp; omega)]

private theorem letter_key (bound : s.regs R.pc < 786432)
    (pc : s.regs R.pc = s.regs R.start + pre.length) (key : s.regs R.key = base128 (pre.take 9)) :
    ∃ t, Run B.letter s B.lookup_name t ∧ t.regs R.key = base128 ((pre ++ [s.regs R.ch]).take 9) ∧
      t.regs R.pc = s.regs R.pc ∧ t.regs R.tok = s.regs R.tok ∧ t.regs R.heap = s.regs R.heap ∧
      t.regs R.start = s.regs R.start ∧ t.regs R.p = s.regs R.p ∧ t.regs R.ch = s.regs R.ch ∧
      t.mem = s.mem := by
  rw [take_snoc]
  by_cases full : 9 ≤ pre.length
  · rw [ite_eq_left full]
    have ge : s.regs R.pc ≥ s.regs R.start + 9 := by omega
    exact ⟨s,.no (decide_eq_false (Nat.not_le.mpr bound)) (.yes (decide_eq_true ge) .refl),
      key,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  rw [ite_eq_right full]
  have small : ¬ s.regs R.pc ≥ s.regs R.start + 9 := by omega
  refine ⟨grow s,.no (decide_eq_false (Nat.not_le.mpr bound)) (.no (decide_eq_false small)
    (.assign (.assign (.assign (.assign (.assign (.assign (.assign (.label .refl))))))))),
    ?_,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  rw [grow_key,key,List.take_of_length_le (by omega)]
  simp [base128]

private def nextChild (s : St) : St :=
  let r := setReg (setReg s R.p (s.regs R.name + 2)) R.pc (s.regs R.pc + 1)
  setReg r R.ch (s.mem (s.regs R.pc + 1))

private def childTest := B.child.drop 3

private theorem child_letter (s : St) :
    Run childTest s (if letter (s.regs R.ch) then B.letter else B.keyword) s := by
  have yes (h : s.regs R.ch = 95 ∨ (48 ≤ s.regs R.ch ∧ s.regs R.ch ≤ 57) ∨
      (65 ≤ s.regs R.ch ∧ s.regs R.ch ≤ 90) ∨ (97 ≤ s.regs R.ch ∧ s.regs R.ch ≤ 122)) :
      letter (s.regs R.ch) = true := by simp [letter,initial,digit]; omega
  have no (h : s.regs R.ch ≠ 95) (v : s.regs R.ch < 48 ∨
      (57 < s.regs R.ch ∧ s.regs R.ch < 65) ∨ (90 < s.regs R.ch ∧ s.regs R.ch < 97) ∨
      122 < s.regs R.ch) : letter (s.regs R.ch) = false := by simp [letter,initial,digit]; omega
  by_cases h : s.regs R.ch = 95
  · rw [ite_eq_left (yes (.inl h))]; exact .yes (decide_eq_true h) .refl
  refine .no (decide_eq_false h) ?_
  by_cases lo : s.regs R.ch < 48
  · rw [no h (.inl lo)]; exact .yes (decide_eq_true lo) .refl
  refine .no (decide_eq_false lo) ?_
  by_cases d : s.regs R.ch ≤ 57
  · rw [ite_eq_left (yes (by omega))]; exact .yes (decide_eq_true d) .refl
  refine .no (decide_eq_false d) ?_
  by_cases low : s.regs R.ch < 65
  · rw [no h (by omega)]; exact .yes (decide_eq_true low) .refl
  refine .no (decide_eq_false low) ?_
  by_cases cap : s.regs R.ch ≤ 90
  · rw [ite_eq_left (yes (by omega))]; exact .yes (decide_eq_true cap) .refl
  refine .no (decide_eq_false cap) ?_
  by_cases gap : s.regs R.ch < 97
  · rw [no h (by omega)]; exact .yes (decide_eq_true gap) .refl
  refine .no (decide_eq_false gap) ?_
  by_cases low : s.regs R.ch ≤ 122
  · rw [ite_eq_left (yes (by omega))]; exact .yes (decide_eq_true low) .refl
  rw [no h (by omega)]; exact .no (decide_eq_false low) (.label .refl)

private theorem child (s : St) : Run B.child s
    (if letter (s.mem (s.regs R.pc+1)) then B.letter else B.keyword) (nextChild s) :=
  .assign (.assign (.assign (child_letter (nextChild s))))

structure LetterDone (s t : St) (a g : Names) (spelling : Bytes) : Prop where
  pool : Pool t.mem (t.regs R.heap) g a
  frame : Below s.mem t.mem
  heap : t.regs R.heap ≤ s.regs R.heap + 5
  pc : t.regs R.pc = s.regs R.pc + 1
  ch : t.regs R.ch = s.mem (s.regs R.pc + 1)
  tok : t.regs R.tok = s.regs R.tok
  start : t.regs R.start = s.regs R.start
  key : t.regs R.key = base128 (spelling.take 9)
  live : g spelling.reverse ≠ 0
  name : t.regs R.name = g spelling.reverse
  link : t.regs R.p = t.regs R.name + 2

theorem letter_step (pool : Pool s.mem (s.regs R.heap) f a)
    (room : s.regs R.heap + 5 ≤ 4310720) (lo : 524288 ≤ s.regs R.pc)
    (bound : s.regs R.pc < 786432) (pc : s.regs R.pc = s.regs R.start + pre.length)
    (key : s.regs R.key = base128 (pre.take 9)) (ch : s.regs R.ch = c)
    (l : Link f pre.reverse (s.regs R.p)) (first : s.regs R.p = 5000 ∨ s.regs R.p = f pre.reverse + 2) :
    ∃ t g, Run B.letter s (if letter (s.mem (s.regs R.pc+1)) then B.letter else B.keyword) t ∧
      LetterDone s t a g (pre ++ [c]) := by
  obtain ⟨r,run,k,rpc,tok,heap,start,p,rc,mem⟩ := letter_key bound pc key
  obtain ⟨t,g,lookup,done⟩ := lookup_name (s := r) (w := pre.reverse) (f := f) (a := a)
    (by rwa [mem,heap]) (by rwa [heap]) (by rwa [p]) (by rwa [p])
  have keep : Below s.mem t.mem := by rw [← mem]; exact done.frame
  have read : t.mem (t.regs R.pc + 1) = s.mem (s.regs R.pc + 1) := by
    rw [done.pc,rpc]; exact keep _ (by omega) (by omega)
  have path := child t
  rw [read] at path
  have eq : (pre ++ [c]).reverse = r.regs R.ch :: pre.reverse := by simp [rc,ch]
  refine ⟨nextChild t,g,run.trans (lookup.trans path),done.pool,keep,?_,?_,read,
    done.tok.trans tok,done.start.trans start,?_,?_,?_,rfl⟩
  · exact Nat.le_trans done.heap (by rw [heap]; exact Nat.le_refl _)
  · exact congrArg (· + 1) (done.pc.trans rpc)
  · rw [← ch]; exact done.key.trans k
  · rw [eq]; exact done.live
  · rw [eq]; exact done.name

end FormLang.Stage2.LogicParserGuest
