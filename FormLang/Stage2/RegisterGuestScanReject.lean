import FormLang.Stage2.RegisterGuestScan
import FormLang.Stage2.RegisterGuestLexerBroken
import FormLang.Stage2.RegisterGuestPassFirst

/-! All lexical failures on a NUL-framed file. Bytes after the first NUL
are not visible to the guest, so an embedded NUL cannot in general be
claimed to reject. An empty visible frame reaches the declaration test
and fails there, not at the span guard. -/
namespace FormLang.Stage2.RegisterGuest
open SelfHost SelfHost.Stage1 NamedParse
open Pass (Rejected)

namespace Lexer

private def Quiet (s : St) := s.mem 524285 = 0 ∧ s.mem 524287 = 0

variable {Inv : Invariant} {q r : Cursor} {s t : St} {d e : Dict} {xs rest : Bytes}
  {g dirty : Bool}

private theorem later {ts : NamedControl.MarkedRow} (w : Window (xs ++ rest) s)
    (quiet : Quiet s) (run : Run q s r t) (seg : Segment d e s t xs.length ts)
    (tail : Window rest t → Quiet t → Rejected r t) : Rejected q s := by
  have lo := w.cursor
  exact (tail (w.tail seg) ⟨(seg.same _ (by omega) (by decide)).trans quiet.1,
    (seg.same _ (by omega) (by decide)).trans quiet.2⟩).prepend run

private theorem reject (cut : TrieCut Inv) (bad : Broken xs) (site : Site q xs)
    (inv : Inv d (s.regs R.heap) s.mem) (flags : Flags dirty g s) (w : Window xs s)
    (quiet : Quiet s) : Rejected q s := by
  induction bad generalizing q s d dirty g with
  | @control c rest illegal =>
    rw [site.normal (by unfold Nonbreak; omega)]
    obtain ⟨t,run,same⟩ := control_reject (s := s) (At_cons.mp w.data).1
      (w.ascii _ (.head _)).1 illegal
    exact ⟨t,run,by rw [same]; exact quiet⟩
  | @overflow c cs rest all stop invalid =>
    have hd := all c (.head _)
    rw [site.normal (by unfold Nonbreak; unfold Digit at hd; omega)]
    have start := Classify.number (s := s) (At_cons.mp w.data).1 hd
    have data := before (xs := c :: cs) (rest := rest) w.data
    obtain ⟨t,run,same⟩ := number_reject (s := fresh s c) all
      (endByte_not stop (by unfold Digit; omega)) data rfl invalid
    exact ⟨t,start.trans run,by rw [same]; exact quiet⟩
  | @name c cs rest id stop _ ih =>
    obtain ⟨rfl,e,t,a⟩ := w.readName site cut inv flags id stop
    exact later (xs := c :: cs) (rest := rest) w quiet a.run a.toSegment
      (ih .scan a.inv (flags.token a))
  | @lit c cs rest v valid stop _ ih =>
    obtain ⟨rfl,t,a⟩ := w.readLit site cut inv flags valid stop
    exact later (xs := c :: cs) (rest := rest) w quiet a.run a.toSegment
      (ih .scan a.inv (flags.token a))
  | @sym c rest sym _ ih =>
    have big := sym.1
    rw [site.normal (by unfold Nonbreak; omega)]
    obtain ⟨t,a⟩ := symbol cut inv sym (w.ascii _ (.head _)).2 (At_cons.mp w.data).1
      w.floor w.slot flags.gap
    exact later (xs := [c]) (rest := rest) w quiet a.run a.toSegment (ih .scan a.inv (flags.token a))
  | @comment cs rest body stop _ ih =>
    rw [site.normal ⟨by decide,by decide⟩]
    have nz (x) (mem : x ∈ cs) := (w.ascii x (.tail _ (List.mem_append_left _ mem))).1
    obtain ⟨r,t,run,there,next,seg,state⟩ := comment flags inv w.floor body nz stop w.data
    exact later (xs := 35 :: cs) (rest := rest) w quiet run seg (ih there next state)
  | @line c rest br _ ih =>
    obtain ⟨t,run,next,seg,state⟩ := site.feed (At_cons.mp w.data).1 br cut inv flags w.floor w.slot
    exact later (xs := [c]) (rest := rest) w quiet run seg (ih .scan next state)
  | @space c rest sp _ ih =>
    rw [site.normal (by unfold Space at sp; unfold Nonbreak; omega)]
    obtain ⟨t,run,next,seg,state⟩ := space inv flags (At_cons.mp w.data).1 sp w.floor
    exact later (xs := [c]) (rest := rest) w quiet run seg (ih .scan next state)

end Lexer

variable {xs : Bytes} {s : St}

/-- The first NUL is the only framing premise. Failure covers both span
checks, forbidden controls, excessive decimal width or value, and empty
input. In all cases the running program reaches its real halt label. -/
theorem scan_reject (nonzero : ∀ c ∈ xs, c ≠ 0) (bad : NamedControl.scan xs = none)
    (input : At s.mem 524288 (xs ++ [0])) : Rejected B.entry s := by
  by_cases empty : xs = []
  · subst xs
    obtain ⟨d,t,path,ready⟩ := prepare_empty (s := s) (At_cons.mp input).1
    exact (Pass.no_rows ready).prepend path
  by_cases ok : Span xs
  · obtain ⟨u,entry,ready⟩ := Entry.start ok input
    obtain ⟨Inv,cut⟩ := trie
    obtain ⟨d,a,intern,pre⟩ := Lexer.prime cut ready ok.2.1 ok.2.2
    exact (Lexer.reject cut (Lexer.broken ok bad) .scan pre.inv pre.flags pre.window
      ⟨pre.split,pre.total⟩).prepend (entry.trans intern)
  · have nz (c) (mem : c ∈ xs) := Nat.pos_of_ne_zero (nonzero c mem)
    have invalid : 131072 < xs.length ∨ ∃ c ∈ xs, 127 < c := by
      by_cases long : 131072 < xs.length
      · exact .inl long
      apply Or.inr
      apply Classical.byContradiction
      intro small
      exact ok ⟨List.length_pos_iff.mpr empty,Nat.le_of_not_lt long,
        fun c mem => ⟨nz c mem,Nat.le_of_not_lt (fun high => small ⟨c,mem,high⟩)⟩⟩
    obtain ⟨_,_,_,_,_,path,clear⟩ := Entry.reject (s := s) (At_append.mp input).1 nz invalid
    exact ⟨_,path,clear⟩

/-- A total lexical boundary from file bytes alone, without assuming that
the scan succeeded or that the declaration/body parser will accept. -/
theorem scan_result (nonzero : ∀ c ∈ xs, c ≠ 0) (input : At s.mem 524288 (xs ++ [0])) :
    match NamedControl.scan xs with
    | none => Rejected B.entry s
    | some ts => ∃ d t, Run B.entry s B.declaration t ∧ ReadyRows d (NamedControl.rows ts) t := by
  cases h : NamedControl.scan xs with
  | none => exact scan_reject nonzero h input
  | some ts =>
    obtain ⟨span,track⟩ := NamedControl.scan_iff.mp h
    exact prepare span track input

end FormLang.Stage2.RegisterGuest
