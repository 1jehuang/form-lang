import FormLang.Stage2.TermParserGuestLexQuote
import FormLang.Stage2.TermParserGuestTrieIdentifier

/-!
# Slot 10 token dispatch

The first read and each branch are executed at the actual command suffix.
The lookahead of `:` may remain in the input. In contrast, `-` and `=`
require a second byte, even at the end of the text.
-/
namespace FormLang.Stage2.TermParserGuest.Lex
open TermSource hiding Run
open SelfHost SelfHost.Stage1

variable {s u : St} {a : Table} {gap : Bool} {c : Nat} {cs : Bytes}

private inductive Choice (c : Nat) : Label → Prop where
  | mark : (c = 40 ∨ c = 41 ∨ c = 44) → Choice c .punctuation
  | colon : c = 58 → Choice c .colon
  | arrow : c = 45 → Choice c .arrow
  | maps : c = 61 → Choice c .mapsTo
  | name : initial c = true → Choice c .identifier
  | quote : c = 64 → Choice c .image_token
  | bad : Choice c .invalid

private def Routed (s : St) (p : Cursor) :=
  ∃ l, Choice (s.regs R.ch) l ∧ Run p s l.cursor s

private theorem Routed.no {p : Cursor} {e : NamedControl.Test 23} {x : Bytes}
    (miss : e.holds s = false) (more : Routed s p) : Routed s (.branch e x :: p) := by
  obtain ⟨l,choice,run⟩ := more; exact ⟨l,choice,.no miss run⟩

private theorem Routed.yes {p : Cursor} {e : NamedControl.Test 23} {l : Label}
    (hit : e.holds s = true) (choice : Choice (s.regs R.ch) l) :
    Routed s (.branch e l.bytes :: p) := ⟨l,choice,.yes hit .refl⟩

private theorem route (nz : s.regs R.ch ≠ 0) (ne : s.regs R.ch ≠ 10) : Routed s B.dispatch := by
  refine .no (decide_eq_false nz) (.no (decide_eq_false ne) ?_)
  by_cases left : s.regs R.ch = 40
  · exact .yes (decide_eq_true left) (.mark (.inl left))
  refine .no (decide_eq_false left) ?_
  by_cases right : s.regs R.ch = 41
  · exact .yes (decide_eq_true right) (.mark (.inr (.inl right)))
  refine .no (decide_eq_false right) ?_
  by_cases comma : s.regs R.ch = 44
  · exact .yes (decide_eq_true comma) (.mark (.inr (.inr comma)))
  refine .no (decide_eq_false comma) ?_
  by_cases colon : s.regs R.ch = 58
  · exact .yes (decide_eq_true colon) (.colon colon)
  refine .no (decide_eq_false colon) ?_
  by_cases arrow : s.regs R.ch = 45
  · exact .yes (decide_eq_true arrow) (.arrow arrow)
  refine .no (decide_eq_false arrow) ?_
  by_cases maps : s.regs R.ch = 61
  · exact .yes (decide_eq_true maps) (.maps maps)
  refine .no (decide_eq_false maps) ?_
  by_cases under : s.regs R.ch = 95
  · exact .yes (decide_eq_true under) (.name (by rw [under]; rfl))
  refine .no (decide_eq_false under) ?_
  by_cases atSign : s.regs R.ch = 64
  · exact .yes (decide_eq_true atSign) (.quote atSign)
  refine .no (decide_eq_false atSign) ?_
  by_cases low : s.regs R.ch < 65
  · exact .yes (decide_eq_true low) .bad
  refine .no (decide_eq_false low) ?_
  by_cases upper : s.regs R.ch ≤ 90
  · exact .yes (decide_eq_true upper) (.name (by simp [initial]; omega))
  refine .no (decide_eq_false upper) ?_
  by_cases middle : s.regs R.ch < 97
  · exact .yes (decide_eq_true middle) .bad
  refine .no (decide_eq_false middle) ?_
  by_cases high : s.regs R.ch > 122
  · exact .yes (decide_eq_true high) .bad
  exact .no (decide_eq_false high) ⟨.identifier,.name (by simp [initial]; omega),.label .refl⟩

def prime (s : St) (c : Nat) := setReg (setReg (setReg s R.ch c) R.val 0) R.tag c

theorem dispatch (le : s.regs R.pc ≤ 524288 + s.regs R.budget)
    (read : s.mem (s.regs R.pc) = c) (ch : space c = false) : Run B.lex s B.dispatch (prime s c) := by
  have a : s.mem (s.regs R.pc) ≠ 32 := fun e => by rw [← read,e] at ch; contradiction
  have b : s.mem (s.regs R.pc) ≠ 9 := fun e => by rw [← read,e] at ch; contradiction
  subst c
  exact .no (decide_eq_false (Nat.not_lt.mpr le)) (.assign (.no (decide_eq_false a)
    (.no (decide_eq_false b) (.assign (.assign .refl)))))

theorem Ready.prime (r : Ready s a gap cs) (c : Nat) : Ready (Lex.prime s c) a gap cs :=
  ⟨r.data,r.clean,r.status,r.pc,r.endpc,r.cap,r.tok,r.triples,r.heap,r.trie,r.spaced⟩

def Picked (s u : St) (a : Table) (c : Nat) (cs : Bytes) :=
  ∃ t b tag rest, Success B.emit_token t u ∧ Piece c cs tag rest ∧
    Pulled s t a b ((c :: cs).length - rest.length) ∧ t.regs R.tag = tagCode tag ∧
    Arg b tag (t.regs R.val) ∧ ∀ i, tag = .reflect i → Requested t.mem i

private theorem second {v : Nat} (r : Ready s a gap (c :: cs)) (nz : v ≠ 0) :
    s.mem (s.regs R.pc+1) = v ↔ cs.head? = some v := by
  have data : At s.mem (s.regs R.pc+1) (cs ++ [0]) := (At_cons.mp r.data).2
  cases cs with
  | nil => rw [(At_cons.mp data).1]; simp [Ne.symm nz]
  | cons => rw [(At_cons.mp data).1]; simp

def increment (s : St) := setReg s R.pc (s.regs R.pc+1)

private theorem simple (r : Ready s a gap (c :: cs)) (ok : Success B.punctuation s u)
    (tag : s.regs R.tag = c) (mark : c = 40 ∨ c = 41 ∨ c = 44) : Picked s u a c cs := by
  have pulled : Pulled s (increment s) a a ((c :: cs).length - cs.length) := by
    rw [List.length_cons,Nat.add_sub_cancel_left]
    exact r.stable rfl rfl rfl rfl rfl rfl rfl
  have next : Success B.emit_token (increment s) u := ok.after (.assign (.label .refl))
  rcases mark with rfl | rfl | rfl
  · exact ⟨_,_,.lpar,_,next,.mark rfl (by decide) rfl,pulled,tag,trivial,by intro i h; cases h⟩
  · exact ⟨_,_,.rpar,_,next,.mark rfl (by decide) rfl,pulled,tag,trivial,by intro i h; cases h⟩
  · exact ⟨_,_,.comma,_,next,.mark rfl (by decide) rfl,pulled,tag,trivial,by intro i h; cases h⟩

private theorem colon (r : Ready s a gap (58 :: cs)) (ok : Success B.colon s u)
    (tag : s.regs R.tag = 58) : Picked s u a 58 cs := by
  by_cases hit : s.mem (s.regs R.pc+1) = 61
  · obtain ⟨rest,rfl⟩ := List.head?_eq_some_iff.mp ((second r (by decide)).mp hit)
    refine ⟨increment (increment (setReg s R.tag 61)),a,.assign,rest,
      ok.after (.no (decide_eq_false (Decidable.not_not.mpr hit))
        (.assign (.assign (.jump (.assign (.label .refl)))))),
      .mark rfl (by decide) rfl,?_,rfl,trivial,by intro i h; cases h⟩
    rw [List.length_cons,List.length_cons,show rest.length + 1 + 1 - rest.length = 2 by omega]
    exact r.stable rfl rfl rfl rfl rfl rfl rfl
  · have no := mt (second r (by decide : 61 ≠ 0)).mpr hit
    refine ⟨increment s,a,.colon,cs,ok.after (.yes (decide_eq_true hit) (.assign (.label .refl))),
      .mark rfl (by decide) (by simp [punctuation,no]),?_,tag,trivial,by intro i h; cases h⟩
    rw [List.length_cons,Nat.add_sub_cancel_left]
    exact r.stable rfl rfl rfl rfl rfl rfl rfl

private theorem arrow (r : Ready s a gap (c :: cs)) (ok : Success B.arrow s u)
    (tag : s.regs R.tag = if c = 45 then 45 else 62) (kind : c = 45 ∨ c = 61) : Picked s u a c cs := by
  obtain ⟨hit,ok⟩ := expected ok r.status
  obtain ⟨rest,rfl⟩ := List.head?_eq_some_iff.mp ((second r (by decide : 62 ≠ 0)).mp hit)
  have next : Success B.emit_token (increment (increment s)) u :=
    ok.after (.assign (.label (.assign (.label .refl))))
  have pulled : Pulled s (increment (increment s)) a a ((c :: 62 :: rest).length - rest.length) := by
    rw [List.length_cons,List.length_cons,show rest.length + 1 + 1 - rest.length = 2 by omega]
    exact r.stable rfl rfl rfl rfl rfl rfl rfl
  rcases kind with rfl | rfl
  · exact ⟨_,_,.arrow,_,next,.mark rfl (by decide) rfl,pulled,tag,trivial,by intro i h; cases h⟩
  · exact ⟨_,_,.maps,_,next,.mark rfl (by decide) rfl,pulled,tag,trivial,by intro i h; cases h⟩

private theorem identifier_cut (r : Ready s a gap (c :: cs)) (ok : Success B.identifier s u)
    (ch : s.regs R.ch = c) (start : initial c = true) : Picked s u a c cs := by
  obtain ⟨t,b,tag,rest,path,done⟩ := identifier ok r.trie r.heap r.pc r.cap r.endpc r.status ch start r.data
  refine ⟨t,b,tag,rest,ok.after path,done.piece,?_,done.tag,done.arg,fun i h => (done.noQuote i h).elim⟩
  refine ⟨done.pc,done.tok,done.spaced,done.budget,done.globals,done.heap,done.trie,done.ext,
    fun k _ hi => done.frame k (.inl hi),?_⟩
  intro i req
  unfold Requested
  rw [done.frame _ (.inl (by omega)),done.frame _ (.inl (by omega))]
  exact req

private theorem routed (r : Ready s a gap (c :: cs)) (ok : Success B.dispatch s u)
    (ne : c ≠ 10) (ch : s.regs R.ch = c) (tag : s.regs R.tag = c) (val : s.regs R.val = 0) :
    Picked s u a c cs := by
  have nz : s.regs R.ch ≠ 0 := fun e => r.clean (List.mem_cons.mpr (.inl (e.symm.trans ch)))
  obtain ⟨l,choice,path⟩ := route nz (by rwa [ch])
  rw [ch] at choice
  have next := ok.after path
  cases choice with
  | bad => exact (next.invalid r.status).elim
  | mark hit => exact simple r next tag hit
  | colon eq => subst eq; exact colon r next tag
  | arrow eq => subst eq; exact arrow r next tag (.inl rfl)
  | maps eq =>
    subst eq
    let x := setReg s R.tag 62
    have ready : Ready x a gap (61 :: cs) :=
      ⟨r.data,r.clean,r.status,r.pc,r.endpc,r.cap,r.tok,r.triples,r.heap,r.trie,r.spaced⟩
    obtain ⟨t,b,tg,rest,out,piece,h,more⟩ := arrow ready (next.after (.assign (.label .refl))) rfl (.inr rfl)
    exact ⟨t,b,tg,rest,out,piece,⟨h.pc,h.tok,h.spaced,h.budget,h.globals,h.heap,h.trie,h.ext,h.frame,h.flags⟩,more⟩
  | name start => exact identifier_cut r next ch start
  | quote eq =>
    subst eq
    obtain ⟨t,i,rest,out,piece,h,code,arg,req⟩ := quote next r val
    exact ⟨t,a,.reflect i,rest,out,piece,h,code,arg,by intro j eq; cases eq; exact req⟩

theorem pick (r : Ready s a gap (c :: cs)) (ok : Success B.lex s u)
    (ne : c ≠ 10) (ch : space c = false) : Picked s u a c cs := by
  have path := dispatch r.letter (At_cons.mp r.data).1 ch
  obtain ⟨t,b,tag,rest,out,piece,h,more⟩ := routed (r.prime c) (ok.after path) ne rfl rfl rfl
  exact ⟨t,b,tag,rest,out,piece,⟨h.pc,h.tok,h.spaced,h.budget,h.globals,h.heap,h.trie,h.ext,h.frame,h.flags⟩,more⟩

end FormLang.Stage2.TermParserGuest.Lex
