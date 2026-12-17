import FormLang.Stage2.ModuleGuestDecideRoot
import FormLang.Stage2.ModuleGuestDecideRow
import FormLang.Stage2.ModuleGuestSection

/-! Traverse arbitrary normalized rows. The induction invariant accounts
for the past by bytes and the concrete symbol table, and the future only
by its input span. An imported nonterm or a read of @ cannot be skipped. -/
namespace FormLang.Stage2.ModuleGuest
open ProofJobs ProofSource SelfHost SelfHost.Stage1

namespace Decision
variable {s t u : St} {prior : List Decl} {line n body goal args : Cells} {d : Decl}
  {src : Source} {xs : List Bound} {x : Bound} {p : Logic} {r : Rule}
variable {ls rest : List Cells} {ys : List Bound} {imp root : Cells}

structure Band (xs : List Bound) (ls : List Cells) (s : St) : Prop where
  low : 8500000 ≤ s.regs R.line
  high : s.regs R.line + ([10].intercalate ls).length ≤ 9286433
  data : At s.mem (s.regs R.line) ([10].intercalate ls ++ [0])
  mode : s.regs R.mode ≠ 0
  ne : ∀ l ∈ ls, l ≠ []
  clean : ∀ l ∈ ls, ∀ c ∈ l, c ≠ 0 ∧ c ≠ 10 ∧ c ≤ 127
  short : s.regs R.mode ≠ 1 → ∀ l ∈ ls, l.length ≤ 131072
  budget : ([10].intercalate (raw xs ++ ls)).length ≤ 786432

structure Traversed (src : Source) (xs : List Bound) (ls : List Cells) (s t : St)
    (ys : List Bound) : Prop where
  run : Run B.row s B.section_done t
  stage : Stage Trie.api src (xs ++ ys) t
  book : RowBook src (xs ++ ys)
  mode : t.regs R.mode = s.regs R.mode
  frame : RowFrame s t
  text : raw ys = ls
  imports : s.regs R.mode = 1 → ∀ d ∈ ys.map Bound.decl, importOK d = true

theorem Band.head (h : Band xs (line :: ls) s) : Row line s ∧ Space xs line := by
  have head := join_prefix [line] ls
  rw [List.intercalate_singleton,List.singleton_append] at head
  have total := join_prefix (raw xs ++ [line]) ls
  rw [List.append_assoc,List.singleton_append] at total
  exact ⟨⟨h.ne _ (.head _),h.clean _ (.head _),h.mode,h.low,by have := h.high; omega,
    Root.firstData h.data,fun localMode => h.short localMode _ (.head _)⟩,Nat.le_trans total h.budget⟩

theorem advance (h : Band xs (x.decl.line :: ls) s) (more : ls ≠ [])
    (done : Processed Trie.api src xs x s t) :
    ∃ u, Run B.row s B.row u ∧ Stage Trie.api src (xs ++ [x]) u ∧
      u.regs R.mode = s.regs R.mode ∧ RowFrame s u ∧ Band (xs ++ [x]) ls u := by
  have bytes := h.data
  have hi := h.high
  rw [List.intercalate_cons_of_ne_nil more,List.append_assoc,List.append_assoc] at bytes
  rw [List.intercalate_cons_of_ne_nil more,List.length_append,List.length_append,List.length_singleton] at hi
  obtain ⟨u,run,stage,mode,frame,line,data⟩ := done.more bytes h.low
  refine ⟨u,run,stage,mode,frame,by have := h.low; omega,by omega,data,
    fun eq => h.mode (mode.symm.trans eq),fun l m => h.ne l (.tail _ m),
    fun l m => h.clean l (.tail _ m),fun ne l m => h.short (by rwa [←mode]) l (.tail _ m),?_⟩
  rw [raw,List.map_append,List.map_append,List.append_assoc]
  exact h.budget

private theorem prepend {a : St} (step : Run B.row s B.row t) (mode : t.regs R.mode = s.regs R.mode)
    (frame : RowFrame s t) (valid : s.regs R.mode = 1 → importOK x.decl = true)
    (tail : Traversed src (xs ++ [x]) ls t a ys) : Traversed src xs (x.decl.line :: ls) s a (x :: ys) := by
  have stage := tail.stage
  have book := tail.book
  rw [List.append_assoc,List.singleton_append] at stage book
  refine ⟨step.trans tail.run,stage,book,tail.mode.trans mode,frame.trans tail.frame,?_,?_⟩
  · change x.decl.line :: raw ys = _
    rw [tail.text]
  intro imp
  exact List.forall_mem_cons.mpr ⟨valid imp,tail.imports (mode.trans imp)⟩

theorem traverse (h : Band xs ls s) (start : Stage Trie.api src xs s) (book : RowBook src xs) :
    Blocked B.row s ∨ ∃ t ys, Traversed src xs ls s t ys := by
  induction ls generalizing xs s with
  | nil =>
    have zero : s.mem (s.regs R.line) = 0 := (At_cons.mp (show At s.mem _ [0] from h.data)).1
    exact .inr ⟨s,[],.yes (decide_eq_true zero) .refl,by rwa [List.append_nil],
      by rwa [List.append_nil],rfl,.same rfl rfl rfl (fun _ _ => rfl),rfl,by simp⟩
  | cons line ls ih =>
    obtain ⟨row,space⟩ := h.head
    rcases decideRow row book start space with bad | ⟨x,rfl,spec,imp⟩
    · exact .inl bad
    obtain ⟨t,done⟩ := process Root.api Rules.api (Expansion.api Trie.api) start spec row.loc imp
    have valid (mode : s.regs R.mode = 1) : importOK x.decl = true := by
      obtain ⟨term,clean⟩ := imp mode
      simp [importOK,term,clean]
    by_cases nil : ls = []
    · subst ls
      obtain ⟨u,path,stage,mode,frame⟩ := done.last (by simpa using h.data) h.low
      exact .inr ⟨u,[x],path,stage,book.snoc spec,mode,frame,rfl,fun m => by simpa using valid m⟩
    obtain ⟨u,step,stage,mode,frame,rest⟩ := advance h nil done
    rcases ih rest stage (book.snoc spec) with bad | ⟨v,ys,tail⟩
    · exact .inl (bad.before step (frame.low start (by decide) (by unfold Apart; decide))
        (frame.low start (by decide) (by unfold Apart; decide)))
    exact .inr ⟨v,x :: ys,prepend step mode frame valid tail⟩

end Decision
end FormLang.Stage2.ModuleGuest
