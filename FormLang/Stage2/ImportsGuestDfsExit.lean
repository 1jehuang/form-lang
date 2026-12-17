import FormLang.Stage2.ImportsGuestDfsReturn
import FormLang.Stage2.ImportsGuestDfsLookup

/-! All terminal DFS continuations. A pending request outranks a depth
failure but not an active cycle or a bad import. The count stays zero on
all three unpublished error branches. -/
namespace FormLang.Stage2.ImportsGuest
open ProofJobs ProofImports SelfHost SelfHost.Stage1

/-- The guest pays for each request on the import line, even for a
partial batch returned on the depth boundary. This does not assume that
the host can answer it or that its subsequent path checks will pass. -/
structure Reply (s : St) (value : Except Stop (Cells × Cells)) : Prop extends
    Published s (ProofImports.publish value).1 (ProofImports.publish value).2 where
  batchBound : (ProofImports.publish value).1 = 1 → (ProofImports.publish value).2.length ≤ 786432

namespace Dfs

def Exit (p : Cursor) (s : St) (reason : Stop) := ∃ t, Run p s B.halt t ∧ Reply t (.error reason)

variable {s t : St} {p q : Cursor} {missing : List Cells} {e : Stop}
  {files : List File} {name body key rest : Cells} {stack : Stack} {st : State} {d : Trie.Dict}

theorem Exit.pre (tail : Exit q t e) (first : Run p s q t) : Exit p s e := by
  obtain ⟨u,run,b⟩ := tail
  exact ⟨u,first.trans run,b⟩

theorem badImport (zero : s.mem 524287 = 0) : Exit B.bad_import s .badImport :=
  ⟨_,Run.store (Run.jump (l := .halt) Run.refl),⟨rfl,zero,At_nil _ _⟩,fun e => by contradiction⟩

theorem Lookup.activeCycle (a : Lookup files name stack st key rest d s)
    (hit : key ∈ path name stack) : Exit B.lookup s .cycle := by
  have stop : Exit B.cycle s .cycle :=
    ⟨_,Run.store (Run.jump (l := .halt) Run.refl),⟨rfl,a.unpublished,At_nil _ _⟩,fun e => by contradiction⟩
  exact stop.pre (a.cycle hit)

/-- The batch copy overwrites earlier normalized output but never its own
input. The byte count includes all name terminators and no extra NUL. -/
theorem Queue.batch (a : Queue s missing) (ne : missing ≠ []) :
    Exit B.batch s (.batch missing.reverse) := by
  let u := setReg (setReg s R.out 1048576) R.p 1850000
  have begin : Run B.batch s B.copy_request u := Run.assign (Run.assign (Run.label Run.refl))
  have cursor := a.cursor
  have size : (asked missing).length ≤ 786432 := by have := a.bound; omega
  have nonempty : asked missing ≠ [] := by
    intro empty
    exact ne (a.empty.mp (by rw [cursor,empty,List.length_nil,Nat.add_zero]))
  obtain ⟨v,run,copied⟩ := Copy.run (s := u) (i := R.p) (j := R.out) (k := R.requests)
    (l := .copy_request) (q := B.copy_request.drop 4) rfl (by decide) (by decide) (by decide)
    nonempty a.data cursor (show 1048576 + (asked missing).length ≤ 1850000 by omega)
  let w := store v 524286 1
  have label : Run (B.copy_request.drop 4) v B.publish w := Run.store (Run.label Run.refl)
  have out : Written w (asked missing) :=
    ⟨At_upd_out (show At v.mem 1048576 (asked missing) from copied.data) (.inl (by decide)),copied.out⟩
  obtain ⟨t,tail,result⟩ := ImportsGuest.publish out (code := 1) rfl
  exact ⟨t,begin.trans (run.trans (label.trans tail)),result,fun _ => size⟩

theorem Lookup.noSpace (a : Lookup files name stack st key rest d s) (full : stack.length = 63) :
    Exit B.checkDepth s (if st.missing.isEmpty then .depth else .batch st.missing.reverse) := by
  have fallback := a.deep full
  split
  · rename_i empty
    have none := a.queue.empty.mpr (List.isEmpty_iff.mp empty)
    have stop : Exit B.deep s .depth :=
      ⟨_,Run.no (decide_eq_false (fun ne => ne none)) (Run.store (Run.label Run.refl)),
        ⟨rfl,a.unpublished,At_nil _ _⟩,fun e => by contradiction⟩
    exact stop.pre fallback
  · rename_i nonempty
    have ne : st.missing ≠ [] := mt List.isEmpty_iff.mpr nonempty
    have retry : Run B.deep s B.batch s :=
      Run.yes (l := .batch) (decide_eq_true (mt a.queue.empty.mp ne)) Run.refl
    exact (a.queue.batch ne).pre (fallback.trans retry)

def report (body : Cells) (st : State) : Except Stop (Cells × Cells) :=
  if st.missing.isEmpty then .ok (emit st.done,body) else .error (.batch st.missing.reverse)

theorem Done.publish (a : Done files name [] st body d s) :
    ∃ t, Run B.done s B.halt t ∧ Reply t (report body st) := by
  obtain ⟨u,done,q,empty,w⟩ := a.root
  unfold report
  split
  · rename_i none
    obtain ⟨t,tail,result⟩ := finish (q.empty.mpr (List.isEmpty_iff.mp none)) empty w
    exact ⟨t,done.trans tail,result,fun e => by contradiction⟩
  · rename_i someNames
    have ne : st.missing ≠ [] := mt List.isEmpty_iff.mpr someNames
    obtain ⟨t,path,result⟩ := q.batch ne
    exact ⟨t,done.trans (Run.yes (l := .batch) (decide_eq_true (mt q.empty.mp ne)) path),result⟩

end Dfs
end FormLang.Stage2.ImportsGuest
