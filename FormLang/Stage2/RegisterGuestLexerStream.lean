import FormLang.Stage2.RegisterGuestLexerComment

/-! Source scanning from arbitrary token and trie contents. Every lexical
track consumes bytes of the original input. A token needs three words and
a new trie node needs five. Both bounds decrease on every iteration, even
when a CRLF, space or comment emits nothing. -/
namespace FormLang.Stage2.RegisterGuest.Lexer
open NamedControl (MarkedRow Tracks)
open SelfHost SelfHost.Stage1 NamedParse

structure Window (xs : Bytes) (s : St) : Prop where
  ascii : ∀ c ∈ xs, 0 < c ∧ c ≤ 127
  data : At s.mem (s.regs R.p) (xs ++ [0])
  lo : 524288 ≤ s.regs R.p
  hi : s.regs R.p + xs.length ≤ 655360
  cursor : 1500012 ≤ s.regs R.cursor
  room : s.regs R.cursor + 3 * xs.length + 3 < 2000000

variable {Inv : Invariant} {q r : Cursor} {s t : St} {d e : Dict} {xs rest : Bytes}
  {ts us : MarkedRow} {dirty g : Bool}

theorem Window.floor (w : Window xs s) : 5050 < s.regs R.cursor := by
  have := w.cursor; omega

theorem Window.slot (w : Window xs s) : s.regs R.cursor + 3 ≤ 2000000 := by
  have := w.room; omega

theorem Window.tail (w : Window (xs ++ rest) s) (step : Segment d e s t xs.length ts) :
    Window rest t := by
  obtain ⟨bytes,data,lo,hi,cursor,room⟩ := w
  rw [List.append_assoc,At_append] at data
  rw [List.length_append] at hi room
  have count := step.count
  refine ⟨(List.forall_mem_append.mp bytes).2,step.remainder data.2 (by omega) ?_,?_,?_,?_,?_⟩
  · rw [List.length_append,List.length_singleton]; omega
  · rw [step.p]; omega
  · rw [step.p]; omega
  · rw [step.cursor]; omega
  · rw [step.cursor]; omega

/-- The source window discharges the separation and lookahead checks for
each maximal name, irrespective of whether later tokens are admissible. -/
theorem Window.readName {c : Nat} {cs : Bytes} (w : Window (c :: (cs ++ rest)) s)
    (site : Site q (c :: (cs ++ rest))) (trie : TrieCut Inv) (inv : Inv d (s.regs R.heap) s.mem)
    (flags : Flags dirty g s) (id : Identifier (c :: cs)) (stop : Stops Part rest) :
    q = B.scan ∧ ∃ e t, Atom Inv d e s t (c :: cs).length (.name (c :: cs),g) := by
  have hd := id.1
  unfold Initial at hd
  refine ⟨site.normal (by unfold Nonbreak; omega),?_⟩
  have hi := w.hi
  have lo := w.lo
  simp only [List.length_append,List.length_cons] at hi
  have data := before (xs := c :: cs) (rest := rest) w.data
  exact name trie inv id (endByte_not stop (by unfold Part Initial Digit; omega)) data
    (.inr ⟨by omega,by rw [List.length_cons]; omega⟩) w.floor w.slot flags.gap

theorem Window.readLit {c v : Nat} {cs : Bytes} (w : Window (c :: (cs ++ rest)) s)
    (site : Site q (c :: (cs ++ rest))) (trie : TrieCut Inv) (inv : Inv d (s.regs R.heap) s.mem)
    (flags : Flags dirty g s) (valid : Decimal (c :: cs) v) (stop : Stops Digit rest) :
    q = B.scan ∧ ∃ t, Atom Inv d d s t (c :: cs).length (.lit v,g) := by
  have hd := valid.2.2.1 c (.head _)
  unfold Digit at hd
  refine ⟨site.normal (by unfold Nonbreak; omega),?_⟩
  have data := before (xs := c :: cs) (rest := rest) w.data
  exact literal trie inv valid (endByte_not stop (by unfold Digit; omega)) data
    w.floor w.slot flags.gap

/-- The last NUL has been read. `p` points at it, rather than after it. -/
def Complete (Inv : Invariant) (d : Dict) (q : Cursor) (s : St) (n : Nat)
    (ts : MarkedRow) (dirty : Bool) : Prop :=
  ∃ e t, Run q s B.end_text t ∧ Inv e (t.regs R.heap) t.mem ∧
    Segment d e s t n ts ∧ Line dirty t

private theorem follow (w : Window (xs ++ rest) s) (head : Run q s r t)
    (step : Segment d e s t xs.length ts)
    (tail : Window rest t → Complete Inv e r t rest.length us dirty) :
    Complete Inv d q s (xs ++ rest).length (ts ++ us) dirty := by
  obtain ⟨f,u,run,inv,seg,line⟩ := tail (w.tail step)
  rw [List.length_append]
  exact ⟨f,u,head.trans run,inv,step.trans seg,line⟩

/-- The dirty bit and gap bit in `Tracks` follow the two physical cursor
registers and the gap register. The induction includes jumps out of the
comment loop that bypass `scan`. -/
theorem stream (trie : TrieCut Inv) (track : Tracks dirty g xs ts) (site : Site q xs)
    (inv : Inv d (s.regs R.heap) s.mem) (flags : Flags dirty g s) (w : Window xs s) :
    Complete Inv d q s xs.length (emitted dirty ts) (trailing dirty ts) := by
  induction track generalizing q s d with
  | done =>
    exact ⟨d,site.finish (At_cons.mp w.data).1 inv flags.line w.floor⟩
  | @name dirty g c cs rest ts id stop _ ih =>
    obtain ⟨rfl,e,t,a⟩ := w.readName site trie inv flags id stop
    exact follow (xs := c :: cs) (rest := rest) (us := emitted true ts) w a.run a.toSegment
      (fun next => ih .scan a.inv (flags.token a) next)
  | @lit dirty g c cs rest ts v valid stop _ ih =>
    obtain ⟨rfl,t,a⟩ := w.readLit site trie inv flags valid stop
    exact follow (xs := c :: cs) (rest := rest) (us := emitted true ts) w a.run a.toSegment
      (fun next => ih .scan a.inv (flags.token a) next)
  | @sym dirty g c rest ts sym _ ih =>
    have big := sym.1
    rw [site.normal (by unfold Nonbreak; omega)]
    obtain ⟨t,a⟩ := symbol trie inv sym (w.ascii _ (.head _)).2 (At_cons.mp w.data).1
      w.floor w.slot flags.gap
    exact follow (xs := [c]) (rest := rest) (us := emitted true ts) w a.run a.toSegment
      (fun next => ih .scan a.inv (flags.token a) next)
  | @comment dirty g cs rest ts body stop _ ih =>
    rw [site.normal ⟨by decide,by decide⟩]
    have nz (x) (mem : x ∈ cs) := (w.ascii x (.tail _ (List.mem_append_left _ mem))).1
    obtain ⟨r,t,run,there,next,seg,state⟩ := comment flags inv w.floor body nz stop w.data
    exact follow (xs := 35 :: cs) (rest := rest) (us := emitted dirty ts) w run seg
      (fun win => ih there next state win)
  | @line dirty g c rest ts br _ ih =>
    obtain ⟨t,run,next,seg,state⟩ := site.feed (At_cons.mp w.data).1 br trie inv flags w.floor w.slot
    exact follow (xs := [c]) (rest := rest) (us := emitted false ts) w run seg
      (fun win => ih .scan next state win)
  | @space dirty g c rest ts sp _ ih =>
    rw [site.normal (by unfold Space at sp; unfold Nonbreak; omega)]
    obtain ⟨t,run,next,seg,state⟩ := space inv flags (At_cons.mp w.data).1 sp w.floor
    exact follow (xs := [c]) (rest := rest) (us := emitted dirty ts) w run seg
      (fun win => ih .scan next state win)

end FormLang.Stage2.RegisterGuest.Lexer
