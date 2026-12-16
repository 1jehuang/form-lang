import FormLang.Stage2.TermParserGuestGrammarCommit

/-!
# Recover the slot 10 grammar and counted output from actual execution

The precondition describes the lexer and snapshot handoff at `declaration`.
The one subroutine cut `Reflect` is consumed exclusively on the executed
`reflect` edge. No declaration names, successful parser derivation, action
counts or decoded terms are assumed. These are named-control results, not
an assertion about lowering, native resource limits or the input reader.
-/
namespace FormLang.Stage2.TermParserGuest
open TermSource SelfHost SelfHost.Stage1

namespace Grammar

private def context (e : Env) (g : Globals) (s : St) (last gap : Bool) (rest : Bytes) : Context :=
  ⟨e,g,s.mem (s.regs R.tok),s.mem (s.regs R.tok+4),last,gap,rest⟩

private theorem prepare {e : Env} {g : Globals} {s : St} {ws vs rest : Bytes} {ts : Tape} {last gap : Bool}
    (h : Before e g ws (vs ++ [if last then 0 else 10,0,gap.toNat] ++ rest) s)
    (wire : Wire e.tab ts vs) (refs : ∀ i b, ⟨.reflect i,b⟩ ∈ ts → e.quotes i) :
    Inv (context e g s last gap rest) [] [] ws ts (named s) := by
  have hi := h.hi
  have data := h.tapeAt
  rw [List.append_assoc] at hi data
  exact ⟨⟨h.dirty,h.budget,h.globals,h.table,h.copied,h.n,h.out,h.data⟩,rfl,rfl,h.stack,h.scope,
    by decide,by decide,trivial,trivial,⟨h.lo,refs,vs,wire,data,hi⟩⟩

/-- Induction over the lexer rows, not an assumed `Batch`. The induction
hypothesis accepts an arbitrary previously committed action prefix. -/
theorem batch (reflect : Reflect) {e : Env} {g : Globals} {s u : St} {ws tape : Bytes} {lines : List Bytes}
    (lexer : Lexed e.tab e.quotes lines tape) (nonempty : lines ≠ [])
    (h : Before e g ws tape s) (ok : Success B.declaration s u) :
    ∃ rows xs, Batch (TermQuote.expand e.snap) g lines rows xs ∧
      Published e (g.length + rows.length) (ws ++ xs) u := by
  induction lexer generalizing s g ws with
  | nil => exact False.elim (nonempty rfl)
  | @cons line ls ts vs rest gap tokens wire refs _ ih =>
    obtain ⟨row,xs,t,read,fresh,cap,live,name,kind,actions,inv,ready⟩ :=
      declaration reflect (prepare h wire refs) h.room tokens ok
    have step := commit inv ready live name fresh cap
    rw [kind,List.append_assoc] at step
    let code := xs ++ [row.kind.opcode,0]
    change (if ls.isEmpty then Published e (g.length + 1) (ws ++ code) u else
      ∃ q, Before e (g ++ [row.name]) (ws ++ code) rest q ∧ Success B.declaration q u) at step
    by_cases last : ls = []
    · subst ls
      refine ⟨[row],code,?_,step⟩
      have head := Batch.cons read fresh actions .nil
      rw [List.append_nil] at head
      exact head
    · rw [ite_eq_right (by simpa using last)] at step
      obtain ⟨q,before,run⟩ := step
      obtain ⟨rows,ys,tail,published⟩ := ih last before run
      have size : (g ++ [row.name]).length + rows.length = g.length + (row :: rows).length := by
        simp only [List.length_append,List.length_cons,List.length_nil]; omega
      rw [size,List.append_assoc] at published
      exact ⟨row :: rows,code ++ ys,.cons read fresh actions tail,published⟩

end Grammar

open Grammar

/-- The published declaration count and every action word come from the
same accepted rows, including the results of quoted atoms. -/
theorem grammar_frame (reflect : Reflect) {s u : St} {m : TermKernel.Mode} {snap : TermQuote.Snapshot}
    {text : Bytes} (started : GrammarStart s m snap text) (ok : Success B.declaration s u) :
    ∃ f, Parsed m (TermQuote.expand snap) text f ∧ At u.mem 1048576 f.words ∧
      u.mem 524287 = f.words.length ∧ u.mem 524285 = f.declared := by
  obtain ⟨tab,quotes,tape,lexer,data,hi,zero,copied⟩ := started.tokens
  let e : Env := ⟨tab,quotes,m,snap⟩
  have before : Before e [] [] tape s := by
    refine ⟨⟨started.status,started.budget,started.globals,fun live => zero live,copied,?_,
      started.out,At_nil _ _⟩,?_,started.stack,started.scope,?_,?_,?_⟩
    · simp [started.n]
    · rw [started.n]; exact Nat.zero_le _
    · exact Nat.le_of_eq started.tok.symm
    · rw [started.tok]; exact hi
    · rw [started.tok]; exact data
  obtain ⟨rows,xs,parsed,published⟩ := batch reflect lexer (List.splitOn_ne_nil _ _) before ok
  change Published e (0 + rows.length) xs u at published
  rw [Nat.zero_add] at published
  exact ⟨⟨xs.length / 2 :: xs,rows⟩,
    ⟨started.span,published.declarations,parsed,published.capacity,published.aligned,rfl⟩,
    published.frame,published.length,published.countAt⟩

/-- The grammar cut for composition with the lexer and snapshot passes. -/
theorem grammar (reflect : Reflect) {s u : St} {m : TermKernel.Mode} {snap : TermQuote.Snapshot}
    {text : Bytes} (started : GrammarStart s m snap text) (ok : Success B.declaration s u) :
    ∃ f, Parsed m (TermQuote.expand snap) text f ∧ At u.mem 1048576 f.words ∧
      u.mem 524287 = f.words.length := by
  obtain ⟨f,parsed,data,length,_⟩ := grammar_frame reflect started ok
  exact ⟨f,parsed,data,length⟩

end FormLang.Stage2.TermParserGuest
