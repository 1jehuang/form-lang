import FormLang.Stage2.ImportsGuestDfsVisit

/-! The actual `done` block reads the current node back from the stack,
marks it completed, then either finishes the root or restores its parent.
The emitted text is normalized postorder, not snapshot order. -/
namespace FormLang.Stage2.ImportsGuest
open ProofJobs ProofImports Trie

def B.parentTest : Cursor := B.done.drop 2

namespace Dfs
variable {files : List File} {stack : Stack} {st : State} {name src key rest body : Cells}
  {d : Dict} {s : St}

private def marked (s : St) (node : Nat) : St := store (setReg s R.node node) (node + 4) 2

private theorem Done.mark (a : Done files name stack st body d s) :
    Run B.done s B.parentTest (marked s (d name)) := by
  have node : s.mem (s.regs R.sp) = d name := by rw [a.top,a.node]
  rw [←node]
  exact Run.assign (Run.store Run.refl)

private theorem Done.frame (a : Done files name stack st body d s) (i : Nat) (lo : i < 4800000) :
    (marked s (d name)).mem i = s.mem i := by
  have := a.db.trie.bounds _ a.live
  exact ite_eq_right (by omega)

private theorem Done.queueAfter (a : Done files name stack st body d s) :
    Queue (marked s (d name)) st.missing := by
  have := a.queue.bound
  exact a.queue.frame rfl (fun _ _ _ => a.frame _ (by omega))

private theorem Done.outAfter (a : Done files name stack st body d s) :
    Written (marked s (d name))
      (emit st.done ++ Line.written (sp stack) (1048576 + (emit st.done).length) body) := by
  have := a.room.out
  exact a.out.frame rfl (fun _ _ _ => a.frame _ (by omega))

private theorem complete_stamp (outside : key ∉ path name stack) :
    stamps (path name stack) {st with done := (key,src) :: st.done} =
      fun x => if x = key then 2 else stamps (path key ((name,rest) :: stack)) st x := by
  funext x
  by_cases hit : x = key
  · subst x; simp [stamps,stems,List.map_cons,outside]
  · rw [path_cons,ite_eq_right hit]
    change (if x ∈ path name stack then 1 else
      if x ∈ key :: stems st.done ∨ x ∈ st.missing then 2 else 0) =
      if x ∈ key :: path name stack then 1 else
      if x ∈ stems st.done ∨ x ∈ st.missing then 2 else 0
    simp only [List.mem_cons,hit,false_or]

/-- The child has completed. The parent resumes at the unconsumed suffix
of its own file, with the newly completed name and no local pending. -/
theorem Done.pop (a : Done files key ((name,rest) :: stack) st (parse src).body d s)
    (outside : key ∉ path name stack) :
    ∃ t, Run B.done s B.next_line t ∧
      Scan files name stack {st with done := (key,src) :: st.done} rest d t := by
  let u := marked s (d key)
  let v := setReg u R.sp (s.regs R.sp - 2)
  let after := {st with done := (key,src) :: st.done}
  have ptr : s.regs R.sp = sp stack + 2 := by rw [a.top,sp_cons]
  have lo : 5002 ≤ sp stack := Nat.le_add_right _ _
  have hi := a.bounds
  have back : Run B.parentTest u B.resume v :=
    Run.no (decide_eq_false (show s.regs R.sp ≠ 5002 by omega)) (Run.assign (Run.label Run.refl))
  have bank : Bank files (path name stack) after d v := by
    have b := a.toBank.paint (key := key) (v := 2) a.live (complete_stamp (src := src) outside)
    exact ⟨b.db,b.marks,b.mode,b.limit,b.unpublished⟩
  have saved : Saved d v.mem ((name,rest) :: stack) :=
    a.saved.frame (.refl _) (fun _ _ _ => a.frame _ (by rw [a.top] at hi; omega))
      (fun _ _ _ => a.frame _ (by omega))
  obtain ⟨parents,live,node,text,bytes⟩ := saved
  have q := a.queueAfter
  have active : Active files name stack after d v := by
    have deep := a.depth
    rw [List.length_cons] at deep
    exact ⟨bank,⟨q.data,q.cursor,q.bound⟩,by omega,
      show s.regs R.sp - 2 = sp stack by omega,parents,live,node⟩
  have out := a.outAfter
  rw [←emit_cons (f := (key,src)) (by simp)] at out
  have room := a.room
  rw [return_cost (src := src)] at room
  have ready : Resume files name stack after rest d v :=
    ⟨active,bytes,text,⟨out.data,out.out⟩,room.out,room.requests,room.heap⟩
  obtain ⟨t,resume,scan⟩ := ready.run
  exact ⟨t,a.mark.trans (back.trans resume),scan⟩

theorem Done.root (a : Done files name [] st body d s) :
    ∃ t, Run B.done s B.finish t ∧ Queue t st.missing ∧
      (t.regs R.pending = 0 ↔ body = []) ∧
      Written t (emit st.done ++ if body = [] then [] else 0 :: body) := by
  have ptr : s.regs R.sp = 5002 := a.top
  have branch : Run B.parentTest (marked s (d name)) B.finish (marked s (d name)) :=
    Run.yes (l := .finish) (decide_eq_true ptr) Run.refl
  have out := a.outAfter
  rw [Line.written,show sp [] = 5002 by rfl,ite_eq_left rfl] at out
  exact ⟨_,a.mark.trans branch,a.queueAfter,a.pending,out⟩

end Dfs
end FormLang.Stage2.ImportsGuest
