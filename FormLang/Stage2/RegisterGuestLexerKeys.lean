import FormLang.Stage2.RegisterGuestLexerStream
import FormLang.Stage2.RegisterGuestEntry

/-! The four keyword spellings run through the same interning and token
writes as source names. The prelude is not initially a source line:
`start = 1500012` is ahead of `cursor` until the fourth token is stored.
No trie addresses or token values are taken as inputs. -/
namespace FormLang.Stage2.RegisterGuest.Lexer
open SelfHost SelfHost.Stage1 NamedParse
open NamedControl (MarkedRow)

variable {Inv : Invariant} {d : Dict} {s : St} {g : Bool} {x rest xs : Bytes} {k : Nat}

private structure Prelude (Inv : Invariant) (d : Dict) (s : St) (xs : Bytes) (k : Nat)
    (g : Bool) : Prop where
  inv : Inv d (s.regs R.heap) s.mem
  data : At s.mem (s.regs R.p) (xs ++ [0])
  stop : s.regs R.p + xs.length = 5025
  cursor : s.regs R.cursor = k
  floor : 1500000 ≤ k
  start : s.regs R.start = 1500012
  gap : s.regs R.gap = g.toNat

private theorem keyword (trie : TrieCut Inv) (pre : Prelude Inv d s (x ++ rest) k g)
    (id : Identifier x) (stop : Stops Part rest) (fit : k + 3 ≤ 1500012) :
    ∃ e t, Atom Inv d e s t x.length (.name x,g) ∧ Prelude Inv e t rest (k+3) false := by
  have stopAt := pre.stop
  rw [List.length_append] at stopAt
  have cur := pre.cursor
  have floor := pre.floor
  obtain ⟨e,t,a⟩ := name trie pre.inv id (endByte_not stop (by unfold Part Initial Digit; omega))
    (before pre.data) (.inl (by omega)) (by omega) (by omega) pre.gap
  have text := pre.data
  rw [List.append_assoc,At_append] at text
  refine ⟨e,t,a,a.inv,?_,?_,?_,by omega,a.start.trans pre.start,a.gap⟩
  · rw [a.p]
    apply At_frame text.2
    intro i lo hi
    rw [List.length_append,List.length_singleton] at hi
    exact a.same _ (by omega) (by omega)
  · rw [a.p]; omega
  · rw [a.cursor,cur]; rfl

private theorem separated (trie : TrieCut Inv) (pre : Prelude Inv d s (x ++ 32 :: rest) k g)
    (id : Identifier x) (more : k + 3 < 1500012) :
    ∃ e t, Run B.scan s B.scan t ∧ Segment d e s t (x.length+1) [(.name x,g)] ∧
      Prelude Inv e t rest (k+3) true := by
  have stop : Stops Part (32 :: rest) := by change ¬Part 32; unfold Part Initial Digit; omega
  obtain ⟨e,u,a,b⟩ := keyword trie pre id stop (by omega)
  obtain ⟨space,text⟩ := At_cons.mp b.data
  have ne : u.regs R.cursor ≠ u.regs R.start := by rw [b.cursor,b.start]; omega
  let t := bump (setReg (fresh u 32) R.gap 1)
  have gap : Segment e e u t 1 [] := Segment.idle a.after rfl rfl rfl rfl
  refine ⟨e,t,a.run.trans (space_after space (.inl rfl) ne),a.toSegment.trans gap,
    b.inv,text,?_,b.cursor,b.floor,b.start,rfl⟩
  have endAt := b.stop
  rw [List.length_cons] at endAt
  change u.regs R.p + 1 + rest.length = 5025
  omega

private def marks : MarkedRow :=
  [(.name registers,false),(.name ifKey,true),(.name gotoKey,true),(.name vectors,true)]

private theorem four (trie : TrieCut Inv) (h : Entry.Ready xs s) :
    ∃ d t, Run B.scan s B.scan t ∧ Segment (fun _ => 0) d s t 25 marks ∧
      Prelude Inv d t [] 1500012 false := by
  have start : Prelude Inv (fun _ => 0) s Entry.keywordText 1500000 false := by
    refine ⟨?_,?_,?_,h.cursor,Nat.le_refl _,h.start,h.gap⟩
    · rw [h.heap]; exact trie.init h.root
    · rw [h.p]; exact h.keywords
    · rw [h.p]; rfl
  obtain ⟨_,_,a,sa,afterR⟩ := separated (x := registers) (rest := ifKey ++ 32 :: (gotoKey ++ 32 :: vectors))
    trie start ((identifier_iff _).mp (by decide)) (by decide)
  obtain ⟨_,_,b,sb,afterI⟩ := separated (x := ifKey) (rest := gotoKey ++ 32 :: vectors)
    trie afterR ((identifier_iff _).mp (by decide)) (by decide)
  obtain ⟨_,_,c,sc,afterG⟩ := separated (x := gotoKey) (rest := vectors)
    trie afterI ((identifier_iff _).mp (by decide)) (by decide)
  obtain ⟨_,_,v,afterV⟩ := keyword (x := vectors) (rest := []) trie afterG
    vectors_scalar.1 trivial (by decide)
  exact ⟨_,_,((a.trans b).trans c).trans v.run,((sa.trans sb).trans sc).trans v.toSegment,afterV⟩

private theorem read_keys {m : Nat → Nat} (data : Tape d m 1500000 marks) : Keys d m :=
  ⟨data.1.code,data.2.1.code,data.2.2.1.code,data.2.2.2.1.code,
    data.1.ok,data.2.1.ok,data.2.2.1.ok,data.2.2.2.1.ok⟩

private def redirect (s : St) := setReg (fresh s 0) R.p 524288

private theorem start_source (atEnd : s.regs R.p = 5025) (zero : s.mem (s.regs R.p) = 0) :
    Run B.scan s B.scan (redirect s) := by
  refine (end_path zero).trans ?_
  exact Run.no (decide_eq_false (fun ne => ne atEnd))
    (Run.assign (Run.jump (l := .scan) Run.refl))

structure Primed (Inv : Invariant) (d : Dict) (xs : Bytes) (s : St) : Prop where
  inv : Inv d (s.regs R.heap) s.mem
  heap : s.regs R.heap ≤ 2000125
  keys : Keys d s.mem
  split : s.mem 524285 = 0
  total : s.mem 524287 = 0
  cursor : s.regs R.cursor = 1500012
  flags : Flags false false s
  window : Window xs s

theorem prime (trie : TrieCut Inv) (h : Entry.Ready xs s) (size : xs.length ≤ 131072)
    (bytes : ∀ c ∈ xs, 0 < c ∧ c ≤ 127) :
    ∃ d t, Run B.scan s B.scan t ∧ Primed Inv d xs t := by
  obtain ⟨d,u,run,seg,b⟩ := four trie h
  have tape := seg.tape
  rw [h.cursor] at tape
  have atEnd : u.regs R.p = 5025 := b.stop
  have next := start_source atEnd (At_cons.mp b.data).1
  have cur := h.cursor
  have heap := seg.heap
  rw [h.heap] at heap
  refine ⟨d,redirect u,run.trans next,b.inv,heap,read_keys tape,
    (seg.same _ (by omega) (by decide)).trans h.split,
    (seg.same _ (by omega) (by decide)).trans h.total,b.cursor,
    ⟨b.start.trans b.cursor.symm,b.gap,fun _ => rfl⟩,bytes,?_,Nat.le_refl _,?_,?_,?_⟩
  · change At u.mem 524288 (xs ++ [0])
    apply At_frame h.text
    intro i lo hi
    rw [List.length_append,List.length_singleton] at hi
    exact seg.same i (by omega) (by omega)
  · change 524288 + xs.length ≤ 655360; omega
  · exact Nat.le_of_eq b.cursor.symm
  · change u.regs R.cursor + 3 * xs.length + 3 < 2000000
    rw [b.cursor]; omega

end FormLang.Stage2.RegisterGuest.Lexer
