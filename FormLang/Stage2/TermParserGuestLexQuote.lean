import FormLang.Stage2.TermParserGuestLexFrame

/-!
# Reading quotation spellings on the actual byte cursor

For each of the three branches, invert every equality with the fixed
ASCII constants. Agreement on a nonzero prefix of NUL-terminated text
also proves that the tested prefix is part of the text, not of the
adjacent spans. The final lookahead is not consumed.
-/
namespace FormLang.Stage2.TermParserGuest.Lex
open TermSource hiding Run
open SelfHost SelfHost.Stage1

variable {s t u : St} {p : Cursor} {cs w : Bytes} {i : Nat}

theorem invalid_miss {test : NamedControl.Test 23}
    (ok : Success (.branch test Label.invalid.bytes :: p) s u) (status : s.mem 524286 ≠ 0) :
    test.holds s = false ∧ Success p s u := by
  cases e : test.holds s with
  | true => exact ((ok.after (q := B.invalid) (.yes e .refl)).invalid status).elim
  | false => exact ⟨rfl,ok.after (.no e .refl)⟩

theorem expected {x y : NamedScalar.Expr 23 true}
    (ok : Success (.branch ⟨x,.ne,y⟩ Label.invalid.bytes :: p) s u) (status : s.mem 524286 ≠ 0) :
    x.eval s = y.eval s ∧ Success p s u := by
  obtain ⟨miss,tail⟩ := invalid_miss ok status
  exact ⟨Decidable.not_not.mp (of_decide_eq_false miss),tail⟩

private def selected (s : St) (i n : Nat) := setReg (setReg s R.val i) R.pc (s.regs R.pc+n)

private def Matched (s u : St) := ∃ w i, reflection w = some i ∧ At s.mem (s.regs R.pc+1) w ∧
  Success B.quote_end (selected s i (w.length+1)) u

private theorem source_token (ok : Success B.source_token s u) (status : s.mem 524286 ≠ 0)
    (first : s.mem (s.regs R.pc+1) = 115) : Matched s u := by
  obtain ⟨_,ok⟩ := invalid_miss ok status
  obtain ⟨a,ok⟩ := expected ok status
  obtain ⟨b,ok⟩ := expected ok status
  obtain ⟨c,ok⟩ := expected ok status
  obtain ⟨d,ok⟩ := expected ok status
  obtain ⟨e,ok⟩ := expected ok status
  refine ⟨[115,111,117,114,99,101],1,rfl,?_,ok.after (.assign (.assign (.jump .refl)))⟩
  rw [At_cons,At_cons,At_cons,At_cons,At_cons,At_cons]
  exact ⟨first,a,b,c,d,e,At_nil _ _⟩

private theorem payload_token (ok : Success B.payload_token s u) (status : s.mem 524286 ≠ 0)
    (first : s.mem (s.regs R.pc+1) = 112) : Matched s u := by
  obtain ⟨_,ok⟩ := invalid_miss ok status
  obtain ⟨a,ok⟩ := expected ok status
  obtain ⟨b,ok⟩ := expected ok status
  obtain ⟨c,ok⟩ := expected ok status
  obtain ⟨d,ok⟩ := expected ok status
  obtain ⟨e,ok⟩ := expected ok status
  obtain ⟨f,ok⟩ := expected ok status
  refine ⟨[112,97,121,108,111,97,100],2,rfl,?_,ok.after (.assign (.assign (.label .refl)))⟩
  rw [At_cons,At_cons,At_cons,At_cons,At_cons,At_cons,At_cons]
  exact ⟨first,a,b,c,d,e,f,At_nil _ _⟩

private theorem matched (ok : Success B.image_token s u) (status : s.mem 524286 ≠ 0)
    (val : s.regs R.val = 0) : Matched s u := by
  obtain ⟨_,ok⟩ := invalid_miss ok status
  by_cases src : s.mem (s.regs R.pc+1) = 115
  · exact source_token (ok.after (.yes (decide_eq_true src) .refl)) status src
  have ok := ok.after (.no (decide_eq_false src) .refl)
  by_cases pay : s.mem (s.regs R.pc+1) = 112
  · exact payload_token (ok.after (.yes (decide_eq_true pay) .refl)) status pay
  have ok := ok.after (.no (decide_eq_false pay) .refl)
  obtain ⟨a,ok⟩ := expected ok status
  obtain ⟨b,ok⟩ := expected ok status
  obtain ⟨c,ok⟩ := expected ok status
  obtain ⟨d,ok⟩ := expected ok status
  obtain ⟨e,ok⟩ := expected ok status
  refine ⟨[105,109,97,103,101],0,rfl,?_,?_⟩
  · rw [At_cons,At_cons,At_cons,At_cons,At_cons]
    exact ⟨a,b,c,d,e,At_nil _ _⟩
  · have same : setReg s R.val 0 = s := by
      refine NamedScalar.State.ext ?_ rfl
      funext i
      by_cases h : i = R.val
      · subst i; exact val.symm
      · exact ite_eq_right h
    rw [selected,same]
    exact ok.after (.assign (.jump .refl))

private def peek (s : St) := setReg s R.ch (s.mem (s.regs R.pc))

private theorem boundary (ok : Success B.quote_end s u) (status : s.mem 524286 ≠ 0) :
    letter (s.mem (s.regs R.pc)) = false ∧ Success B.emit_image (peek s) u := by
  let x := s.mem (s.regs R.pc)
  have ok := ok.after (t := peek s) (.assign .refl)
  obtain ⟨ne,ok⟩ := invalid_miss ok status
  have ne : x ≠ 95 := of_decide_eq_false ne
  by_cases a : x < 48
  · exact ⟨by change letter x = false; simp [letter,initial,digit]; omega,
      ok.after (.yes (decide_eq_true a) .refl)⟩
  obtain ⟨lo,ok⟩ := invalid_miss (ok.after (.no (decide_eq_false a) .refl)) status
  have lo : ¬x ≤ 57 := of_decide_eq_false lo
  by_cases b : x < 65
  · exact ⟨by change letter x = false; simp [letter,initial,digit]; omega,
      ok.after (.yes (decide_eq_true b) .refl)⟩
  obtain ⟨mid,ok⟩ := invalid_miss (ok.after (.no (decide_eq_false b) .refl)) status
  have mid : ¬x ≤ 90 := of_decide_eq_false mid
  by_cases c : x < 97
  · exact ⟨by change letter x = false; simp [letter,initial,digit]; omega,
      ok.after (.yes (decide_eq_true c) .refl)⟩
  obtain ⟨hi,ok⟩ := invalid_miss (ok.after (.no (decide_eq_false c) .refl)) status
  have hi : ¬x ≤ 122 := of_decide_eq_false hi
  exact ⟨by change letter x = false; simp [letter,initial,digit]; omega,ok.after (.label .refl)⟩

private theorem prefix_of_data {mem : Mem} {pc : Nat} (data : At mem pc (cs ++ [0]))
    (tested : At mem pc w) (clean : 0 ∉ w) :
    ∃ rest, cs = w ++ rest ∧ At mem (pc+w.length) (rest ++ [0]) := by
  induction w generalizing pc cs with
  | nil => exact ⟨cs,rfl,data⟩
  | cons x xs ih =>
    obtain ⟨test,tests⟩ := At_cons.mp tested
    cases cs with
    | nil =>
      have bad := test.symm.trans (At_cons.mp data).1
      exact (clean (List.mem_cons.mpr (.inl bad.symm))).elim
    | cons y ys =>
      obtain ⟨read,tail⟩ := At_cons.mp data
      cases test.symm.trans read
      obtain ⟨rest,rfl,more⟩ := ih tail tests (fun h => clean (.tail _ h))
      exact ⟨rest,rfl,by rw [List.length_cons,show pc + (xs.length+1) = pc+1+xs.length by omega]; exact more⟩

private theorem reflection_word (found : reflection w = some i) :
    i < 3 ∧ 0 ∉ w ∧ ∀ d ∈ w, letter d = true := by
  rcases reflection_iff.mp found with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;>
    rw [← List.all_eq_true] <;> decide

private def mark (s : St) :=
  setReg (store (store s 4999 1) (4999-s.regs R.val) 1) R.tag 12

private theorem mark_frame (s : St) (k : Nat) (lo : 5000 ≤ k) : (mark s).mem k = s.mem k := by
  simp only [mark,setReg,store,Isa.upd,ite_eq_right (show k ≠ 4999 - s.regs R.val by omega),
    ite_eq_right (show k ≠ 4999 by omega)]

private theorem mark_flag (s : St) (k : Nat) (keep : s.mem k ≠ 0) : (mark s).mem k ≠ 0 := by
  simp only [mark,setReg,store,Isa.upd]
  split
  · exact Nat.one_ne_zero
  · split
    · exact Nat.one_ne_zero
    · exact keep

private theorem mark_req (s : St) (small : s.regs R.val < 3) : Requested (mark s).mem (s.regs R.val) := by
  refine ⟨small,?_,?_⟩ <;> simp [mark,store,setReg,Isa.upd]

/-- Successful dispatch of `@` entails a complete spelling, a non-letter
lookahead and both memory flags, even if the flag words initially differ. -/
theorem quote (ok : Success B.image_token s u) {a : Table} {gap : Bool}
    (r : Ready s a gap (64 :: cs)) (val : s.regs R.val = 0) :
    ∃ t i rest, Success B.emit_token t u ∧ Piece 64 cs (.reflect i) rest ∧
      Pulled s t a a ((64 :: cs).length - rest.length) ∧
      t.regs R.tag = 12 ∧ t.regs R.val = i ∧ Requested t.mem i := by
  obtain ⟨w,i,found,bytes,ok⟩ := matched ok r.status val
  obtain ⟨small,clean,all⟩ := reflection_word found
  obtain ⟨rest,rfl,tail⟩ := prefix_of_data (At_cons.mp r.data).2 bytes clean
  obtain ⟨stop,next⟩ := boundary ok r.status
  let x := peek (selected s i (w.length+1))
  have vi : x.regs R.val = i := rfl
  have word : TermSource.Run w rest := by
    refine ⟨all,?_⟩
    cases rest with
    | nil => trivial
    | cons c cs =>
      have hit := (At_cons.mp tail).1
      change letter (s.mem (s.regs R.pc + (w.length+1))) = false at stop
      rw [show s.regs R.pc + (w.length+1) = s.regs R.pc+1+w.length by omega,hit] at stop
      exact stop
  refine ⟨mark x,i,rest,next.after (.store (.store (.assign (.jump .refl)))),.quote word found,
    ?_,rfl,vi,mark_req x small⟩
  refine ⟨?_,rfl,rfl,rfl,rfl,?_,?_,Extends.refl,fun k lo _ => mark_frame x k lo,?_⟩
  · change s.regs R.pc + (w.length+1) = _
    rw [List.length_cons,List.length_append]; omega
  · change s.regs R.heap ≤ 4700004 + 4 * (s.regs R.pc + (w.length+1) - 524288)
    exact Nat.le_trans r.heap (Nat.add_le_add_left (Nat.mul_le_mul_left _
      (Nat.sub_le_sub_right (Nat.le_add_right _ _) _)) _)
  · exact r.trie.frame fun k lo _ => mark_frame x k (by omega)
  · intro j req
    exact ⟨req.1,mark_flag x _ req.2.1,mark_flag x _ req.2.2⟩

end FormLang.Stage2.TermParserGuest.Lex
