import FormLang.Stage2.RegisterGuestLexerSpace

/-! A comment consumes its body and loads the next break or NUL. It jumps
*directly* to `line_feed` or `end_text`, not back to `scan`. The induction
on lexical tracks therefore has three possible entry sites. -/
namespace FormLang.Stage2.RegisterGuest.Lexer
open SelfHost SelfHost.Stage1 NamedParse

inductive Site : Cursor → Bytes → Prop where
  | scan {xs} : Site B.scan xs
  | done : Site B.end_text []
  | line {c xs} (br : c = 10 ∨ c = 13) : Site B.line_feed (c :: xs)

variable {Inv : Invariant} {d : Dict} {s : St} {q : Cursor} {c stop : Nat} {xs cs rest : Bytes}
  {g dirty : Bool}

theorem Site.normal (atPC : Site q (c :: xs)) (other : Nonbreak c) : q = B.scan := by
  cases atPC with
  | scan => rfl
  | line br => unfold Nonbreak at other; omega

theorem Site.finish (atPC : Site q []) (zero : s.mem (s.regs R.p) = 0)
    (inv : Inv d (s.regs R.heap) s.mem) (line : Line dirty s) (floor : 5050 < s.regs R.cursor) :
    ∃ t, Run q s B.end_text t ∧ Inv d (t.regs R.heap) t.mem ∧ Segment d d s t 0 [] ∧ Line dirty t := by
  cases atPC with
  | scan =>
    refine ⟨_,end_path zero,inv,Segment.idle floor rfl rfl rfl rfl,?_⟩
    unfold Line; exact line
  | done => exact ⟨s,Run.refl,inv,Segment.idle floor rfl rfl rfl rfl,line⟩

theorem Site.feed (atPC : Site q (c :: xs)) (read : s.mem (s.regs R.p) = c)
    (br : c = 10 ∨ c = 13) (trie : TrieCut Inv) (inv : Inv d (s.regs R.heap) s.mem)
    (h : Flags dirty g s) (floor : 5050 < s.regs R.cursor) (room : s.regs R.cursor + 3 ≤ 2000000) :
    ∃ t, Run q s B.scan t ∧ Inv d (t.regs R.heap) t.mem ∧
      Segment d d s t 1 (if dirty then [lf] else []) ∧ Flags false false t := by
  cases atPC with
  | line => exact line_feed trie inv h floor room
  | scan =>
    obtain ⟨t,path,next,seg,flags⟩ := line_feed (s := fresh s c) trie inv (h.fresh c) floor room
    have first : Segment d d s (fresh s c) 0 [] := Segment.idle floor rfl rfl rfl rfl
    exact ⟨_,(line_path read br).trans path,next,first.trans seg,flags⟩

def endByte : Bytes → Nat
  | [] => 0
  | c :: _ => c

theorem endByte_not {P : Nat → Prop} (stop : Stops P rest) (zero : ¬P 0) :
    ¬P (endByte rest) := by cases rest <;> assumption

theorem before {m : Nat → Nat} {p : Nat} (here : At m p ((xs ++ rest) ++ [0])) :
    At m p (xs ++ [endByte rest]) := by
  rw [List.append_assoc,At_append] at here
  refine At_append.mpr ⟨here.1,At_cons.mpr ⟨?_,At_nil _ _⟩⟩
  cases rest <;> exact (At_cons.mp here.2).1

private def look (s : St) (c : Nat) := setReg (bump s) R.ch c

private theorem read (h : s.mem (s.regs R.p + 1) = c) :
    Run B.comment s (B.comment.drop 2) (look s c) := by
  subst c; exact Run.assign (Run.assign Run.refl)

private theorem body (nonbreak : ∀ c ∈ cs, Nonbreak c) (nz : ∀ c ∈ cs, 0 < c)
    (last : stop = 0 ∨ stop = 10 ∨ stop = 13) (data : At s.mem (s.regs R.p+1) (cs ++ [stop])) :
    ∃ t, Run B.comment s (if stop = 0 then B.end_text else B.line_feed) t ∧
      t.regs R.p = s.regs R.p + 1 + cs.length ∧ t.mem = s.mem ∧
      t.regs R.heap = s.regs R.heap ∧ t.regs R.cursor = s.regs R.cursor ∧
      t.regs R.start = s.regs R.start ∧ t.regs R.gap = s.regs R.gap := by
  induction cs generalizing s with
  | nil =>
    refine ⟨look s stop,(read (s := s) (At_cons.mp data).1).trans ?_,rfl,rfl,rfl,rfl,rfl,rfl⟩
    rcases last with rfl | rfl | rfl
    · exact Run.yes (l := .end_text) rfl Run.refl
    · exact Run.no rfl (Run.no rfl (Run.no rfl (Run.label Run.refl)))
    · exact Run.no rfl (Run.yes (l := .line_feed) rfl Run.refl)
  | cons c cs ih =>
    obtain ⟨hd,tl⟩ := At_cons.mp data
    obtain ⟨nb,bs⟩ := List.forall_mem_cons.mp nonbreak
    obtain ⟨pos,ps⟩ := List.forall_mem_cons.mp nz
    have step : Run B.comment s B.comment (look s c) :=
      (read (s := s) hd).trans (Run.no (decide_eq_false (Nat.ne_of_gt pos))
        (Run.no (decide_eq_false nb.2) (Run.yes (l := .comment) (decide_eq_true nb.1) Run.refl)))
    obtain ⟨t,tail,p,same⟩ := ih (s := look s c) bs ps tl
    change t.regs R.p = s.regs R.p + 1 + 1 + cs.length at p
    exact ⟨_,step.trans tail,by rw [List.length_cons]; omega,same⟩

/-- Arbitrary non-LF/CR ASCII, including otherwise invalid controls,
may occur in the comment. The first subsequent delimiter is not consumed. -/
theorem comment (h : Flags dirty g s) (inv : Inv d (s.regs R.heap) s.mem)
    (floor : 5050 < s.regs R.cursor) (nonbreak : ∀ c ∈ cs, Nonbreak c)
    (nz : ∀ c ∈ cs, 0 < c) (stop : Stops Nonbreak rest)
    (data : At s.mem (s.regs R.p) ((35 :: (cs ++ rest)) ++ [0])) :
    ∃ q t, Run B.scan s q t ∧ Site q rest ∧ Inv d (t.regs R.heap) t.mem ∧
      Segment d d s t (cs.length+1) [] ∧ Flags dirty g t := by
  obtain ⟨hash,text⟩ := At_cons.mp data
  have start : Run B.scan s B.comment (fresh s 35) :=
    (Classify.punctuation (s := s) hash (by unfold Part Initial Digit; omega)).trans
      (Run.no rfl (Run.yes (l := .comment) rfl Run.refl))
  have edge : (endByte rest = 0 ∨ endByte rest = 10 ∨ endByte rest = 13) ∧
      Site (if endByte rest = 0 then B.end_text else B.line_feed) rest := by
    cases rest with
    | nil => exact ⟨.inl rfl,.done⟩
    | cons c tail =>
      have br : c = 10 ∨ c = 13 := by
        change ¬Nonbreak c at stop
        unfold Nonbreak at stop; omega
      refine ⟨.inr br,?_⟩
      rw [endByte,ite_eq_right (by omega)]
      exact .line br
  obtain ⟨t,path,p,mem,heap,cursor,first,gap⟩ :=
    body (s := fresh s 35) nonbreak nz edge.1 (before (xs := cs) (rest := rest) text)
  change t.regs R.p = s.regs R.p + 1 + cs.length at p
  refine ⟨_,_,start.trans path,edge.2,?_,Segment.idle floor mem (by omega) cursor heap,
    ?_,gap.trans h.gap,h.clean⟩
  · rw [heap,mem]; exact inv
  · unfold Line; rw [first,cursor]; exact h.line

end FormLang.Stage2.RegisterGuest.Lexer
