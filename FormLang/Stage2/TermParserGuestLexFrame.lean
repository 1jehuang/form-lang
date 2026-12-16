import FormLang.Stage2.TermParserGuestLexCut
import FormLang.Stage2.TermParserGuestTrie

/-!
# Live intervals of the slot 10 lexer

There is one triple at most per consumed byte, plus the trailing NUL.
New identifiers grow in a separate interval. The only low words that
lexing may change are the three monotone quotation flags. No postcondition
on the *contents* of the unused part of any of these regions is needed.
-/
namespace FormLang.Stage2.TermParserGuest.Lex
open TermSource hiding Run
open SelfHost SelfHost.Stage1

structure Ready (s : St) (a : Table) (gap : Bool) (xs : Bytes) : Prop where
  data : At s.mem (s.regs R.pc) (xs ++ [0])
  clean : 0 ∉ xs
  status : s.mem 524286 ≠ 0
  pc : 524288 ≤ s.regs R.pc
  endpc : s.regs R.pc + xs.length ≤ 524288 + s.regs R.budget
  cap : s.regs R.budget ≤ 786432
  tok : 2300000 ≤ s.regs R.tok
  triples : s.regs R.tok ≤ 2300000 + 3*(s.regs R.pc - 524288)
  heap : s.regs R.heap ≤ 4700004 + 4*(s.regs R.pc - 524288)
  trie : Trie s.mem (s.regs R.heap) a
  spaced : s.regs R.spaced = gap.toNat

/-- One or more iterations. `n` excludes the trailing NUL, `ws` includes
all emitted triples (possibly the final NUL). -/
structure Segment (s t : St) (a b : Table) (n : Nat) (ws : Bytes) : Prop where
  pc : t.regs R.pc = s.regs R.pc + n
  tok : t.regs R.tok = s.regs R.tok + ws.length
  top : t.regs R.tok ≤ 4700000
  budget : t.regs R.budget = s.regs R.budget
  globals : t.regs R.globals = s.regs R.globals
  heap : t.regs R.heap ≤ 4700004 + 4*(t.regs R.pc - 524288)
  trie : Trie t.mem (t.regs R.heap) b
  ext : Extends a b
  frame : ∀ k, 5000 ≤ k → k < s.regs R.tok → t.mem k = s.mem k
  flags : ∀ i, Requested s.mem i → Requested t.mem i
  data : At t.mem (s.regs R.tok) ws

/-- The `emit_token` cut, before the three stores. -/
structure Pulled (s t : St) (a b : Table) (n : Nat) : Prop where
  pc : t.regs R.pc = s.regs R.pc + n
  tok : t.regs R.tok = s.regs R.tok
  spaced : t.regs R.spaced = s.regs R.spaced
  budget : t.regs R.budget = s.regs R.budget
  globals : t.regs R.globals = s.regs R.globals
  heap : t.regs R.heap ≤ 4700004 + 4*(t.regs R.pc - 524288)
  trie : Trie t.mem (t.regs R.heap) b
  ext : Extends a b
  frame : ∀ k, 5000 ≤ k → k < 4700000 → t.mem k = s.mem k
  flags : ∀ i, Requested s.mem i → Requested t.mem i

variable {s t u : St} {a b d : Table} {gap : Bool} {xs ys ws vs : Bytes} {n m : Nat}

theorem Ready.room (r : Ready s a gap xs) : s.regs R.tok + 3 ≤ 4700000 := by
  have := r.endpc; have := r.cap; have := r.triples; omega

theorem Ready.letter (r : Ready s a gap xs) : s.regs R.pc ≤ 524288 + s.regs R.budget := by
  have := r.endpc; omega

theorem Ready.stable (r : Ready s a gap xs) (pc : t.regs R.pc = s.regs R.pc + n)
    (tok : t.regs R.tok = s.regs R.tok) (spaced : t.regs R.spaced = s.regs R.spaced)
    (budget : t.regs R.budget = s.regs R.budget) (globals : t.regs R.globals = s.regs R.globals)
    (heap : t.regs R.heap = s.regs R.heap) (mem : t.mem = s.mem) : Pulled s t a a n := by
  refine ⟨pc,tok,spaced,budget,globals,?_,?_,Extends.refl,fun k _ _ => congrFun mem k,?_⟩
  · have := r.heap; omega
  · rw [heap,mem]; exact r.trie
  · rw [mem]; exact fun _ h => h

theorem Segment.trans (left : Segment s t a b n ws) (right : Segment t u b d m vs)
    (lo : 2300000 ≤ s.regs R.tok) : Segment s u a d (n+m) (ws ++ vs) := by
  refine ⟨?_,?_,right.top,right.budget.trans left.budget,right.globals.trans left.globals,
    right.heap,right.trie,Extends.trans left.ext right.ext,?_,fun i h => right.flags i (left.flags i h),?_⟩
  · rw [right.pc,left.pc,Nat.add_assoc]
  · rw [right.tok,left.tok,List.length_append,Nat.add_assoc]
  · intro k low high
    exact (right.frame k low (by rw [left.tok]; omega)).trans (left.frame k low high)
  · rw [At_append,← left.tok]
    exact ⟨At_frame left.data fun k low high => right.frame k (by omega) (by rwa [left.tok]),right.data⟩

theorem Segment.next (seg : Segment s t a b n ws) (r : Ready s a gap xs)
    {gap' : Bool} (spaced : t.regs R.spaced = gap'.toNat)
    (suf : ∃ pre, xs = pre ++ ys ∧ n = pre.length) (size : ws.length ≤ 3*n) : Ready t b gap' ys := by
  obtain ⟨pre,rfl,rfl⟩ := suf
  have pc := seg.pc
  have endpc := r.endpc
  rw [List.length_append] at endpc
  have cap := r.cap
  have lo := r.pc
  have tok := r.tok
  have bound := r.triples
  have next := seg.tok
  have budget := seg.budget
  refine ⟨?_,?_,?_,by omega,by omega,by omega,by omega,by omega,seg.heap,seg.trie,spaced⟩
  · have data := r.data
    rw [List.append_assoc,At_append] at data
    rw [pc]
    apply At_frame data.2
    intro k low high
    rw [List.length_append,List.length_cons,List.length_nil] at high
    exact seg.frame k (by omega) (by omega)
  · exact fun h => r.clean (List.mem_append_right pre h)
  · rw [seg.frame _ (by decide) (by omega)]; exact r.status

def emit (s : St) :=
  let p := s.regs R.tok
  let s := store (store (store s p (s.regs R.tag)) (p+1) (s.regs R.val)) (p+2) (s.regs R.spaced)
  setReg (setReg s R.tok (p+3)) R.spaced 0

theorem emit_more (nz : s.regs R.tag ≠ 0) : Run B.emit_token s B.lex (emit s) :=
  .store (.store (.store (.assign (.assign (.yes (decide_eq_true nz) .refl)))))

theorem emit_end (zero : s.regs R.tag = 0) : Run B.emit_token s B.snapshot (emit s) :=
  .store (.store (.store (.assign (.assign (.no (decide_eq_false (Decidable.not_not.mpr zero)) .refl)))))

private theorem emit_frame (s : St) (k : Nat) (outside : k < s.regs R.tok ∨ s.regs R.tok + 3 ≤ k) :
    (emit s).mem k = s.mem k := by
  simp only [emit,setReg,store,Isa.upd,ite_eq_right (show k ≠ s.regs R.tok+2 by omega),
    ite_eq_right (show k ≠ s.regs R.tok+1 by omega),ite_eq_right (show k ≠ s.regs R.tok by omega)]

theorem emit_flags (lo : 2300000 ≤ s.regs R.tok) (i : Nat) (req : Requested s.mem i) :
    Requested (emit s).mem i := by
  unfold Requested
  rw [emit_frame _ _ (.inl (by omega)),emit_frame _ _ (.inl (by omega))]
  exact req

private theorem emit_data (s : St) :
    At (emit s).mem (s.regs R.tok) [s.regs R.tag,s.regs R.val,s.regs R.spaced] := by
  simp [At_cons,emit,store,setReg,Isa.upd]

theorem Pulled.emit (h : Pulled s t a b n) (r : Ready s a gap xs) :
    Segment s (emit t) a b n [t.regs R.tag,t.regs R.val,gap.toNat] := by
  have lo : 2300000 ≤ t.regs R.tok := h.tok.symm ▸ r.tok
  have hi : t.regs R.tok + 3 ≤ 4700000 := h.tok.symm ▸ r.room
  refine ⟨h.pc,congrArg (·+3) h.tok,hi,h.budget,h.globals,h.heap,?_,h.ext,?_,
    fun i req => emit_flags lo i (h.flags i req),?_⟩
  · exact h.trie.frame fun i low _ => emit_frame t i (.inr (by omega))
  · intro k low high
    exact (emit_frame t k (.inl (by rwa [h.tok]))).trans (h.frame k low (by have := r.room; omega))
  · rw [← h.tok,← r.spaced,← h.spaced]
    exact emit_data t

end FormLang.Stage2.TermParserGuest.Lex
