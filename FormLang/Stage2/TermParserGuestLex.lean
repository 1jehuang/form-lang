import FormLang.Stage2.TermParserGuestLexDispatch

/-!
# Complete slot 10 byte lexer

Invert the execution a token at a time. Each recursive call consumes a
nonempty prefix, even for whitespace. The cut retains both the precise
suffix of the source and the suffix of the machine tape. An identifier
may be followed by any number of further trie allocations.
-/
namespace FormLang.Stage2.TermParserGuest.Lex
open TermSource hiding Run
open SelfHost SelfHost.Stage1

variable {s t u : St} {a : Table} {gap : Bool} {c : Nat} {cs : Bytes}

private def skipped (s : St) (c : Nat) := increment (setReg (setReg s R.ch c) R.spaced 1)

private theorem whitespace (r : Ready s a gap (c :: cs)) (blank : space c = true) :
    Run B.lex s B.lex (skipped s c) ∧ Segment s (skipped s c) a a 1 [] := by
  have read : s.mem (s.regs R.pc) = c := (At_cons.mp r.data).1
  constructor
  · subst c
    refine .no (decide_eq_false (Nat.not_lt.mpr r.letter)) (.assign ?_)
    by_cases sp : s.mem (s.regs R.pc) = 32
    · exact .yes (decide_eq_true sp) (.assign (.assign (.jump .refl)))
    have tab := (of_decide_eq_true blank).resolve_left sp
    exact .no (decide_eq_false sp) (.yes (decide_eq_true tab) (.assign (.assign (.jump .refl))))
  · refine ⟨rfl,rfl,?_,rfl,rfl,?_,r.trie,Extends.refl,fun _ _ _ => rfl,fun _ h => h,At_nil _ _⟩
    · change s.regs R.tok ≤ 4700000; have := r.room; omega
    · change s.regs R.heap ≤ 4700004 + 4*(s.regs R.pc+1-524288)
      exact Nat.le_trans r.heap (Nat.add_le_add_left (Nat.mul_le_mul_left _
        (Nat.sub_le_sub_right (Nat.le_add_right _ _) _)) _)

private theorem newline (r : Ready s a gap (10 :: cs)) :
    ∃ t, Run B.lex s B.lex t ∧ Segment s t a a 1 [10,0,gap.toNat] ∧ t.regs R.spaced = 0 := by
  let x := increment (prime s 10)
  have first : Run B.lex s B.dispatch (prime s 10) := dispatch r.letter (At_cons.mp r.data).1 rfl
  have path : Run B.dispatch (prime s 10) B.emit_token x :=
    .no rfl (.yes rfl (.assign (.label .refl)))
  have step : Pulled s x a a 1 := r.stable rfl rfl rfl rfl rfl rfl rfl
  have nz : x.regs R.tag ≠ 0 := by exact Nat.succ_ne_zero 9
  exact ⟨emit x,first.trans (path.trans (emit_more nz)),step.emit r,rfl⟩

private theorem terminal (r : Ready s a gap []) :
    ∃ t, Run B.lex s B.snapshot t ∧ Segment s t a a 0 [0,0,gap.toNat] := by
  have first : Run B.lex s B.dispatch (prime s 0) := dispatch r.letter (At_cons.mp r.data).1 rfl
  have step : Pulled s (prime s 0) a a 0 := r.stable rfl rfl rfl rfl rfl rfl rfl
  exact ⟨_,first.trans (.yes rfl (emit_end rfl)),step.emit r⟩

/-- One advance in the nonterminal case. The last field lifts the tail's
per-line cut back through this step. It only needs extension of the final
name table and preservation of flags that were already set. -/
private def Advance (s u : St) (a : Table) (gap : Bool) (xs : Bytes) :=
  ∃ t b rest front gap', Success B.lex t u ∧ Ready t b gap' rest ∧ rest.length < xs.length ∧
    Segment s t a b (xs.length - rest.length) front ∧
    ∀ {v : St} {d : Table} {tail : Bytes}, Extends b d →
      (∀ i, Requested t.mem i → Requested v.mem i) →
      Cut d (Requested v.mem) gap' rest tail → Cut d (Requested v.mem) gap xs (front ++ tail)

private theorem advance (r : Ready s a gap (c :: cs)) (ok : Success B.lex s u) :
    Advance s u a gap (c :: cs) := by
  have count : (c :: cs).length - cs.length = 1 := Nat.add_sub_cancel_left _ _
  by_cases nl : c = 10
  · subst c
    obtain ⟨t,run,seg,zero⟩ := newline r
    refine ⟨t,a,cs,[10,0,gap.toNat],false,ok.after run,
      seg.next r zero ⟨[10],rfl,rfl⟩ (Nat.le_refl 3),
      Nat.lt_succ_self _,?_,?_⟩
    · rw [count]; exact seg
    · intro v d tail _ _ cut; exact .lf cut
  cases blank : space c with
  | true =>
    obtain ⟨run,seg⟩ := whitespace r blank
    refine ⟨_,a,cs,[],true,ok.after run,seg.next r rfl ⟨[c],rfl,rfl⟩ (by decide),
      Nat.lt_succ_self _,?_,?_⟩
    · rw [count]; exact seg
    · intro v d tail _ _ cut; exact .skip blank cut
  | false =>
    obtain ⟨t,b,tag,rest,next,piece,h,code,arg,flag⟩ := pick r ok nl blank
    have nz : t.regs R.tag ≠ 0 := by rw [code]; exact code_ne tag
    have seg := h.emit r
    have size : rest.length < (c :: cs).length := Nat.lt_succ_of_le piece.length_le
    have ready : Ready (emit t) b false rest := by
      apply seg.next r rfl
      · obtain ⟨pre,eq⟩ := piece.suffix
        exact ⟨c :: pre,by rw [eq]; rfl,by simp only [eq,List.length_cons,List.length_append]; omega⟩
      · simp only [List.length_cons,List.length_nil] at size ⊢; omega
    refine ⟨emit t,b,rest,_,false,next.after (emit_more nz),ready,size,seg,?_⟩
    intro v d tail ext keep cut
    rw [code]
    have low : 2300000 ≤ t.regs R.tok := by rw [h.tok]; exact r.tok
    exact Cut.emit nl blank piece (arg_extend ext arg)
      (fun i eq => keep i (emit_flags low i (flag i eq))) cut

/-- The whole suffix up to the snapshot branch, without assumptions on
which tokens are recognizable or what a lookup in the trie will return. -/
theorem loop {s : St} {a : Table} {gap : Bool} {cs : Bytes} (r : Ready s a gap cs)
    (ok : Success B.lex s u) :
    ∃ t b ws, Success B.snapshot t u ∧ Segment s t a b cs.length ws ∧
      Cut b (Requested t.mem) gap cs ws := by
  cases cs with
  | nil =>
    obtain ⟨_,path,seg⟩ := terminal r
    exact ⟨_,_,_,ok.after path,seg,.done⟩
  | cons c cs =>
    obtain ⟨t,b,rest,front,g,next,ready,size,seg,lift⟩ := advance r ok
    obtain ⟨v,d,tail,done,remaining,cut⟩ := loop ready next
    have all := seg.trans remaining r.tok
    rw [Nat.sub_add_cancel (Nat.le_of_lt size)] at all
    exact ⟨v,d,front ++ tail,done,all,lift remaining.ext remaining.flags cut⟩
termination_by cs.length
decreasing_by subst_vars; exact size

end FormLang.Stage2.TermParserGuest.Lex

namespace FormLang.Stage2.TermParserGuest
open TermSource hiding Run
open SelfHost SelfHost.Stage1

/-- All LF-separated lines, the allocated node table, and the three
uncorrupted counted input spans are obtained from the same job. -/
theorem lexer {s u : St} {m : TermKernel.Mode} {snap : TermQuote.Snapshot} {text : Bytes}
    (h : Started s m snap text) (ok : Success B.lex s u) :
    ∃ t, Success B.snapshot t u ∧ Scanned t m snap text := by
  have data := h.input.data
  rw [packet,At_append,List.length_append,List.length_singleton] at data
  have ready : Lex.Ready s emptyTable false text := by
    refine ⟨by rw [h.pc]; exact data.1,h.input.span.2.2,h.status,by rw [h.pc]; decide,?_,?_,
      by rw [h.tok]; decide,by rw [h.tok,h.pc]; decide,by rw [h.heap,h.pc]; decide,?_,h.spaced⟩
    · rw [h.pc,h.budget]; exact Nat.add_le_add_left h.input.span.2.1 _
    · rw [h.budget]; cases m <;> decide
    · rw [h.heap]; exact Trie.initial h.root
  obtain ⟨t,b,ws,done,seg,cut⟩ := Lex.loop ready ok
  have pc : t.regs R.pc = 524288 + text.length := seg.pc.trans (by rw [h.pc])
  have room := h.input.room
  simp only [packet,List.length_append,List.length_cons,List.length_nil] at room
  have start : SnapshotStart t snap := by
    refine ⟨?_,by omega,by omega,?_,h.input.fits⟩
    · rw [seg.frame _ (by decide) (by rw [h.tok]; decide)]; exact h.status
    · rw [pc,Nat.add_assoc]
      exact At_frame data.2 fun k low high => seg.frame k (by omega) (by rw [h.tok]; omega)
  refine ⟨t,done,h.input.span,start,seg.globals.trans h.globals,seg.budget.trans h.budget,
    b,ws,cut.lexed,?_,?_,seg.trie.zero⟩
  · rw [← h.tok]; exact seg.data
  · rw [← h.tok,← seg.tok]; exact seg.top

end FormLang.Stage2.TermParserGuest
