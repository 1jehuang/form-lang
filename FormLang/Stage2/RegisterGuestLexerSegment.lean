import FormLang.Stage2.RegisterGuestRows

/-! A lexical segment consumes bytes and contributes zero or more triples.
Earlier triples stay valid across *both* the growing dictionary and later
stores. The same frame covers the untouched source, apart from the root
pointer of the physical trie at address 5050. -/
namespace FormLang.Stage2.RegisterGuest.Lexer
open NamedControl (Marked MarkedRow)
open SelfHost SelfHost.Stage1 NamedParse

abbrev Invariant := Dict → Nat → (Nat → Nat) → Prop

structure Segment (d e : Dict) (s t : St) (used : Nat) (ts : MarkedRow) : Prop where
  floor : 5050 < s.regs R.cursor
  keep : Extends d e
  same : ∀ i, i < s.regs R.cursor → i ≠ 5050 → t.mem i = s.mem i
  p : t.regs R.p = s.regs R.p + used
  cursor : t.regs R.cursor = s.regs R.cursor + 3 * ts.length
  heap : t.regs R.heap ≤ s.regs R.heap + 5 * used
  count : ts.length ≤ used
  tape : Tape e t.mem (s.regs R.cursor) ts

variable {Inv : Invariant} {d e f : Dict} {s t u : St} {n k : Nat} {ts us : MarkedRow}

theorem Segment.idle (floor : 5050 < s.regs R.cursor) (mem : t.mem = s.mem)
    (p : t.regs R.p = s.regs R.p + n) (cursor : t.regs R.cursor = s.regs R.cursor)
    (heap : t.regs R.heap = s.regs R.heap) : Segment d d s t n [] :=
  ⟨floor,.refl _,fun _ _ _ => congrFun mem _,p,cursor,by omega,Nat.zero_le _,trivial⟩

theorem Segment.trans (a : Segment d e s t n ts) (b : Segment e f t u k us) :
    Segment d f s u (n+k) (ts ++ us) := by
  have atCursor := a.cursor
  refine ⟨a.floor,a.keep.trans b.keep,?_,?_,?_,?_,?_,?_⟩
  · exact fun i lo ne => (b.same i (by omega) ne).trans (a.same i lo ne)
  · rw [b.p,a.p,Nat.add_assoc]
  · rw [b.cursor,atCursor,List.length_append,Nat.mul_add,Nat.add_assoc]
  · have := a.heap; have := b.heap; omega
  · rw [List.length_append]; exact Nat.add_le_add a.count b.count
  · have floor := a.floor
    apply Tape.append (a.tape.transport b.keep fun i lo hi => b.same i (by omega) (by omega))
    rw [← atCursor]
    exact b.tape

theorem Segment.after (a : Segment d e s t n ts) : 5050 < t.regs R.cursor := by
  rw [a.cursor]; have := a.floor; omega

theorem Segment.remainder (a : Segment d e s t n ts) {xs : Bytes}
    (here : At s.mem (s.regs R.p + n) xs) (lo : 5050 < s.regs R.p)
    (hi : s.regs R.p + n + xs.length ≤ s.regs R.cursor) : At t.mem (t.regs R.p) xs := by
  rw [a.p]
  exact At_frame here fun i left right => a.same i (by omega) (by omega)

/-- A complete scan of one name, number, or punctuation token. In
particular lexing does not change the start of this line. -/
structure Atom (Inv : Invariant) (d e : Dict) (s t : St) (n : Nat) (w : Marked) : Prop
    extends Segment d e s t n [w] where
  run : Run B.scan s B.scan t
  inv : Inv e (t.regs R.heap) t.mem
  gap : t.regs R.gap = 0
  start : t.regs R.start = s.regs R.start

/-- The name and number loops stop just before the stores. For punctuation
the input pointer is incremented immediately after the first store. -/
def put (s : St) (d : Dict) (tok : Token) : St :=
  let a := s.regs R.cursor
  let m := Isa.upd s.mem a (tag d tok)
  let m := match tok with
    | .lit v => Isa.upd m (a+2) v
    | _ => m
  let t := {s with mem := Isa.upd m (a+1) (s.regs R.gap)}
  setReg (setReg t R.cursor (a+3)) R.gap 0

variable {tok : Token} {g : Bool}

private theorem put_out (s : St) (d : Dict) (tok : Token) (i : Nat)
    (away : i < s.regs R.cursor ∨ s.regs R.cursor + 3 ≤ i) :
    (put s d tok).mem i = s.mem i := by
  cases tok <;> simp only [put,setReg,upd_apply,
    ite_eq_right (show i ≠ s.regs R.cursor + 1 by omega),
    ite_eq_right (show i ≠ s.regs R.cursor + 2 by omega),
    ite_eq_right (show i ≠ s.regs R.cursor by omega)]

private theorem put_cell (ok : known d tok) (gap : s.regs R.gap = g.toNat) :
    Cell d (put s d tok).mem (s.regs R.cursor) (tok,g) := by
  refine ⟨?_,?_,?_,ok⟩
  · cases tok <;> simp [put,setReg]
  · simp [put,setReg,gap]
  · intro v hit
    change tok = .lit v at hit
    subst tok
    simp [put,setReg]

theorem put_inv (trie : TrieCut Inv) (tok : Token) (inv : Inv d (s.regs R.heap) s.mem)
    (floor : 5050 < s.regs R.cursor) (room : s.regs R.cursor + 3 ≤ 2000000) :
    Inv d ((put s d tok).regs R.heap) (put s d tok).mem :=
  trie.frame inv (put_out s d tok _ (.inl floor))
    (fun i lo _ => put_out s d tok _ (.inr (by omega)))

/-- Assemble the segment frame from the precise effects of the pre-store
loop. The writes themselves occupy at most one triple. -/
theorem put_segment (floor : 5050 < s.regs R.cursor) (pos : 0 < n)
    (ok : known e tok) (ext : Extends d e)
    (same : ∀ i, i < s.regs R.cursor → i ≠ 5050 → t.mem i = s.mem i)
    (cursor : t.regs R.cursor = s.regs R.cursor) (p : t.regs R.p = s.regs R.p + n)
    (heap : t.regs R.heap ≤ s.regs R.heap + 5 * n) (gap : t.regs R.gap = g.toNat) :
    Segment d e s (put t e tok) n [(tok,g)] := by
  refine ⟨floor,ext,?_,p,?_,heap,pos,?_,trivial⟩
  · exact fun i lo ne => (put_out t e tok i (.inl (by omega))).trans (same i lo ne)
  · exact congrArg (· + 3) cursor
  · rw [← cursor]; exact put_cell ok gap

end FormLang.Stage2.RegisterGuest.Lexer
