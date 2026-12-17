import FormLang.Stage2.ModuleGuestDecideSection
import FormLang.Stage2.ModuleGuestSpan
import FormLang.Stage2.ProofImportsSpace
import FormLang.Stage2.ProofImportsRows

/-! The two declaration bands are slices of the original mounted input.
A single separator may be needed to rejoin them for the shared term job.
Its slot comes from resolution, not a stronger caller capacity premise. -/
namespace FormLang.Stage2.ModuleGuest
open ProofJobs ProofSource SelfHost SelfHost.Stage1

namespace Decision
variable {s t u : St} {prior : List Decl} {line n body goal args : Cells} {d : Decl}
  {src : Source} {xs : List Bound} {x : Bound} {p : Logic} {r : Rule}
variable {ls rest : List Cells} {ys : List Bound} {imp root : Cells}
variable {files : List ProofImports.File} {v : St} {pc : Cursor}

def locals (root : Cells) := (rows root).dropWhile ordinary

def shell (root : Cells) : Source :=
  ⟨(rows root).takeWhile ordinary,[],(locals root).map (fun l => Decl.mk [] l .term)⟩

theorem partition (root : Cells) : rows root = (shell root).body ++ locals root :=
  List.takeWhile_append_dropWhile.symm

theorem localLen (root : Cells) : lines (shell root).locals = [10].intercalate (locals root) := by
  simp [shell,lines,List.map_map,Function.comp_def]

theorem localSuffix (root : Cells) : ∃ pre, root = pre ++ [10].intercalate (locals root) := by
  obtain ⟨pre,h⟩ := join_suffix (shell root).body (locals root)
  rw [←partition,rows_exact] at h
  exact ⟨pre,h⟩

theorem programBound (root : Cells) : (shell root).program.length ≤ root.length := by
  have h := join_prefix (shell root).body (locals root)
  rw [←partition,rows_exact] at h
  exact h

theorem bands_fit (res : ProofImports.Resolved true files imp root) :
    ([10].intercalate (rows imp ++ locals root)).length ≤ 786432 := by
  have sum := res.spare
  obtain ⟨pre,eq⟩ := localSuffix root
  have len := congrArg List.length eq
  rw [List.length_append] at len
  by_cases hi : rows imp = []
  · rw [hi,List.nil_append]; omega
  by_cases hr : locals root = []
  · rw [hr,List.append_nil,rows_exact]; omega
  rw [join_append hi hr,rows_exact,List.length_append,List.length_cons]
  omega

structure Entered (imp root : Cells) (s t : St) : Prop where
  run : Run B.entry s B.row t
  pending : Pending t
  prog : (shell root).programOK = true
  stage : Stage Trie.api (shell root) [] t
  mode : t.regs R.mode = 1
  first : t.regs R.line = 8500000
  ptr : t.mem 5002 = rootBase imp + root.length - ([10].intercalate (locals root)).length
  high : ∀ a, 8500000 ≤ a → t.mem a = s.mem a

theorem enter (init : Span.Ready imp root s t) (valid : (shell root).programOK = true)
    (h : RootDone imp root (shell root) t u) (small : root.length ≤ 131072) :
    Entered imp root s u := by
  have len := programBound root
  have out : (preamble (shell root)).length ≤ 1048576 := by
    rw [preamble,List.length_cons,List.length_append,List.length_singleton]; omega
  have cap : Capacity (shell root) [] := ⟨by simpa [sent] using out,by decide,by decide⟩
  have stream : Stream (sent (shell root) []) u := by
    rw [show sent (shell root) [] = preamble (shell root) by simp [sent]]
    exact ⟨h.program,h.out⟩
  have buf : Joined (terms []) u := ⟨At_nil _ _,h.names.trans init.names,
    At_nil _ _,h.terms.trans init.terms,fun no => False.elim (no rfl)⟩
  have keep (i) (a : i ≠ 5001) (b : i ≠ 5002) (lo : i < 1048576) := h.frame i a b (.inl lo)
  have pending := (show Pending t from ⟨init.status,init.length⟩).move (t := u)
    (keep _ (by decide) (by decide) (by decide)) (keep _ (by decide) (by decide) (by decide))
  have empty := (keep 5000 (by decide) (by decide) (by decide)).trans init.empty
  have count := (keep 524285 (by decide) (by decide) (by decide)).trans init.count
  refine ⟨init.run.trans h.run,pending,valid,⟨Trie.init empty (h.heap.trans init.heap),
    count,stream,buf,cap⟩,h.mode,h.line,by rw [h.localPtr,localLen],?_⟩
  intro i big
  exact (h.frame i (by omega) (by omega) (by omega)).trans (init.frame i (by omega) (by omega))

theorem imports (input : Input imp root s) (res : ProofImports.Resolved true files imp root)
    (span : spanOK true imp root = true) (h : Entered imp root s t) : Band [] (rows imp) t := by
  have sum := res.spare
  obtain ⟨data,rest⟩ := At_append.mp input.data
  have terminated : At s.mem 8500000 (imp ++ [0]) :=
    At_append.mpr ⟨data,At_cons.mpr ⟨(At_cons.mp rest).1,At_nil _ _⟩⟩
  refine ⟨by rw [h.first]; decide,by rw [h.first,rows_exact]; omega,?_,by rw [h.mode]; decide,
    res.rows_nonempty.1,rows_clean (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp span).1).2,
    (fun ne => False.elim (ne h.mode)),?_⟩
  · rw [h.first,rows_exact]
    exact At_frame terminated fun a lo _ => h.high a lo
  · change ([10].intercalate (rows imp)).length ≤ _
    rw [rows_exact]; omega

theorem localBand (input : Input imp root s) (res : ProofImports.Resolved true files imp root)
    (span : spanOK true imp root = true) (h : Entered imp root s t) (fr : RowFrame t u)
    (done : Stage Trie.api (shell root) xs u) (texts : raw xs = rows imp)
    (mode : u.regs R.mode = 2) (line : u.regs R.line = t.mem 5002) : Band xs (locals root) u := by
  obtain ⟨pre,eq⟩ := localSuffix root
  have len := congrArg List.length eq
  rw [List.length_append] at len
  have sum := res.spare
  rw [h.ptr] at line
  have lo : 8500000 ≤ u.regs R.line := by unfold rootBase at line; omega
  have data : At s.mem (rootBase imp) (root ++ [0]) := (At_cons.mp (At_append.mp input.data).2).2
  rw [eq,List.append_assoc] at data
  have ptr : u.regs R.line = rootBase imp + pre.length := by omega
  refine ⟨lo,by unfold rootBase at line; omega,?_,by omega,res.rows_nonempty.2,?_,?_,?_⟩
  · have tail := (At_append.mp data).2
    rw [←ptr] at tail
    exact At_frame tail fun i a _ => (fr.high done (by omega)).trans (h.high i (by omega))
  · exact fun l m => rows_clean (Bool.and_eq_true_iff.mp span).2 l ((List.dropWhile_sublist _).subset m)
  · exact fun _ l m => res.root_row_bound l ((List.dropWhile_sublist _).subset m)
  · rw [texts]; exact bands_fit res

end Decision
end FormLang.Stage2.ModuleGuest
