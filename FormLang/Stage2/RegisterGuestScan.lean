import FormLang.Stage2.RegisterGuestLexerKeys
import FormLang.Stage2.RegisterGuestLexerTrie
import FormLang.Stage2.RegisterGuestTerminate

/-!
# The running assembler from entry to `declaration`

This is the common lexer for scalar and vector programs. The spelling
relation is on caller bytes, not an assumed token tape. The actual trie
starts with one null pointer, the four keywords are interned first, and
all name tags, literal values, gaps and line endings are recovered from
the final RAM. No initial scratch contents, free nodes, successful parser
or machine-safety premise is needed for this named execution.
-/
namespace FormLang.Stage2.RegisterGuest
open NamedControl (Tracks MarkedRow)
open NamedParse (Span Bytes)
open SelfHost

variable {xs : Bytes} {ts : MarkedRow} {s : St}

namespace Lexer

private theorem source {Inv : Invariant} {d : Dict} (cut : TrieCut Inv)
    (pre : Primed Inv d xs s) (size : xs.length ≤ 131072) (track : Tracks false false xs ts) :
    ∃ e t, Run B.scan s B.parse t ∧ Scanned e ts t := by
  obtain ⟨e,t,run,inv,seg,line⟩ := stream cut track .scan pre.inv pre.flags pre.window
  have cur := pre.cursor
  have p := seg.p
  have lo := pre.window.lo
  have next : Run B.end_text t B.parse t :=
    Run.yes (l := .parse) (decide_eq_true (show t.regs R.p ≠ 5025 by omega)) Run.refl
  have cursor := seg.cursor
  have count := seg.count
  refine ⟨e,t,run.trans next,cut.sound inv,?_,pre.keys.transport seg.keep ?_,
    (seg.same _ (by omega) (by decide)).trans pre.split,
    (seg.same _ (by omega) (by decide)).trans pre.total,?_,by omega,?_,line⟩
  · have := seg.heap; have := pre.heap; omega
  · exact fun i left right => seg.same i (by omega) (by omega)
  · rwa [cur] at cursor
  · rw [← cur]; exact seg.tape

end Lexer

/-- The lower-level span guard also admits an empty frame. In that case
`declaration` will compare the zero terminator to the nonzero keyword. -/
theorem scan_ascii (size : xs.length ≤ 131072) (bytes : ∀ c ∈ xs, 0 < c ∧ c ≤ 127)
    (track : Tracks false false xs ts) (input : At s.mem 524288 (xs ++ [0])) :
    ∃ d t, Run B.entry s B.parse t ∧ Scanned d ts t := by
  obtain ⟨u,entry,ready⟩ := Entry.beginScan size bytes input
  obtain ⟨Inv,cut⟩ := trie
  obtain ⟨d,a,intern,pre⟩ := Lexer.prime cut ready size bytes
  obtain ⟨e,t,run,scanned⟩ := Lexer.source cut pre size track
  exact ⟨e,t,entry.trans (intern.trans run),scanned⟩

theorem scan (span : Span xs) (track : Tracks false false xs ts)
    (input : At s.mem 524288 (xs ++ [0])) :
    ∃ d t, Run B.entry s B.parse t ∧ Scanned d ts t := scan_ascii span.2.1 span.2.2 track input

/-- Exactly the nonempty marked rows in source order, one LF per row,
and a zero tag at the end. Every triple lies below every allocated node. -/
theorem prepare (span : Span xs) (track : Tracks false false xs ts)
    (input : At s.mem 524288 (xs ++ [0])) :
    ∃ d t, Run B.entry s B.declaration t ∧ ReadyRows d (NamedControl.rows ts) t := by
  obtain ⟨d,u,run,scanned⟩ := scan span track input
  obtain ⟨t,finish,ready⟩ := Lexer.terminate scanned
  exact ⟨d,t,run.trans finish,ready⟩

theorem prepare_empty (zero : s.mem 524288 = 0) :
    ∃ d t, Run B.entry s B.declaration t ∧ ReadyRows d [] t := by
  have data : At s.mem 524288 ([] ++ [0]) := Stage1.At_cons.mpr ⟨zero,Stage1.At_nil _ _⟩
  obtain ⟨d,u,run,scanned⟩ := scan_ascii (by decide : ([] : Bytes).length ≤ 131072)
    (by simp) .done data
  obtain ⟨t,finish,ready⟩ := Lexer.terminate scanned
  exact ⟨d,t,run.trans finish,ready⟩

end FormLang.Stage2.RegisterGuest
