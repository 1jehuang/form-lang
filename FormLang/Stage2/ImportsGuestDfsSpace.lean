import FormLang.Stage2.ImportsGuestSys
import FormLang.Stage2.ImportsGuestCuts

/-!
# Space accounting through depth-first resolution

At a scan cursor, reserve one word per active file, the unconsumed
suffixes (including the current one), and the raw text of all files not
active or completed. A fresh edge transfers the child's entire source
out of `unused`. Its import line pays for the new frame's single word.
The accounting covers paths returning a batch or error, not just success.
-/
namespace FormLang.Stage2.ImportsGuest.Dfs
open ProofJobs ProofImports

/-- Suspended frames pair a name with the still unprocessed suffix of
that file. `path` includes the current name, which is not suspended. -/
abbrev Stack := List File

def path (name : Cells) (stack : Stack) := name :: stems stack

def sp (stack : Stack) := 5002 + 2 * stack.length

def reserve (stack : Stack) := raw stack + stack.length

def unused (files : List File) (active : List Cells) (done : List File) : Nat :=
  (files.map (fun f => if f.1 ∈ active ∨ f.1 ∈ stems done then 0 else f.2.length)).sum

def later (files : List File) (name : Cells) (stack : Stack) (done : List File) :=
  unused files (path name stack) done + reserve stack

def fuel (files : List File) (name : Cells) (stack : Stack) (done : List File) (src : Cells) :=
  later files name stack done + src.length + 1

structure Room (s : St) (n : Nat) : Prop where
  out : s.regs R.out + n ≤ 1835009
  requests : s.regs R.requests + n ≤ 2636433
  heap : s.regs R.heap + 5 * n ≤ 15285765

variable {files done : List File} {active : List Cells} {stack : Stack} {key name src rest : Cells}
  {s : St}

theorem sp_cons : sp ((name,rest) :: stack) = sp stack + 2 := by
  simp only [sp,List.length_cons]; omega

theorem path_cons : path key ((name,rest) :: stack) = key :: path name stack := rfl

private theorem reserve_cons : reserve ((name,rest) :: stack) = reserve stack + rest.length + 1 := by
  simp only [reserve,raw,List.map_cons,List.sum_cons,List.length_cons]; omega

private theorem unused_bound : unused files active done ≤ raw files := by
  induction files with
  | nil => exact Nat.le_refl _
  | cons f fs ih =>
    simp only [unused,raw,List.map_cons,List.sum_cons] at ih ⊢
    split <;> omega

private theorem unused_irrel (absent : key ∉ stems files) :
    unused files (key :: active) done = unused files active done := by
  unfold unused; congr 1
  apply List.map_congr_left
  intro f hf
  have ne : f.1 ≠ key := fun eq => absent (List.mem_map.mpr ⟨f,hf,eq⟩)
  simp [ne]

private theorem unused_child (nodup : (stems files).Nodup) (file : (key,src) ∈ files)
    (outside : key ∉ active) (new : key ∉ stems done) :
    unused files active done = unused files (key :: active) done + src.length := by
  induction files with
  | nil => contradiction
  | cons f fs ih =>
    obtain ⟨fresh,tail⟩ := List.nodup_cons.mp nodup
    rcases List.mem_cons.mp file with rfl | mem
    · have same : unused fs (key :: active) done = unused fs active done := unused_irrel fresh
      simp only [unused,List.map_cons,List.sum_cons] at same ⊢
      rw [same]
      simp [outside,new,Nat.add_comm]
    · have ne : f.1 ≠ key := fun eq => fresh (List.mem_map.mpr ⟨_,mem,eq.symm⟩)
      have sub := ih tail mem
      simp only [unused,List.map_cons,List.sum_cons] at sub ⊢
      simp only [List.mem_cons,ne,false_or,sub,Nat.add_assoc]

private theorem unused_return :
    unused files (key :: active) done = unused files active ((key,src) :: done) := by
  unfold unused; congr 1
  apply List.map_congr_left
  intro f _
  simp only [stems,List.map_cons,List.mem_cons,or_assoc,or_left_comm]

theorem initialRoom {f : File} {fs : List File} {d : Trie.Dict}
    (ok : Snapshot true (f :: fs)) (a : Ready f (f :: fs) d s) :
    fuel (f :: fs) f.1 [] [] f.2 ≤ 786433 ∧
      s.regs R.heap + 5 * fuel (f :: fs) f.1 [] [] f.2 ≤ 15285765 := by
  have left : unused (f :: fs) (path f.1 []) [] ≤ raw fs := by
    have h := unused_bound (files := fs) (active := path f.1 []) (done := [])
    simpa [unused,path] using h
  have amount : fuel (f :: fs) f.1 [] [] f.2 ≤ raw (f :: fs) + 1 := by
    change unused _ _ _ + 0 + f.2.length + 1 ≤ f.2.length + raw fs + 1
    omega
  have : raw (f :: fs) ≤ 786432 := ok.total
  have := a.charge
  omega

theorem child_cost (nodup : (stems files).Nodup) (file : (key,src) ∈ files)
    (outside : key ∉ path name stack) (new : key ∉ stems done) :
    fuel files key ((name,rest) :: stack) done src = fuel files name stack done rest + 1 := by
  unfold fuel later
  rw [unused_child nodup file outside new,path_cons,reserve_cons]; omega

theorem return_cost :
    later files key ((name,rest) :: stack) done = fuel files name stack ((key,src) :: done) rest := by
  unfold fuel later
  rw [path_cons,reserve_cons,unused_return (src := src)]; omega

/-- The guest inserts a separator only when a previous nonempty body has
actually been emitted. -/
private theorem join_last (rows : List Cells) (body : Cells) :
    [10].intercalate (rows ++ [body]) =
    [10].intercalate rows ++ (if rows = [] then body else 10 :: body) := by
  induction rows with
  | nil => simp
  | cons r rs ih =>
    cases rs with
    | nil => simp [List.intercalate_cons_cons]
    | cons s ss =>
      rw [List.cons_append,List.intercalate_cons_of_ne_nil (by simp),ih,
        List.intercalate_cons_cons,ite_eq_right (by simp),ite_eq_right (by simp)]
      simp only [List.append_assoc]

private theorem joined_empty {rows : List Cells} (valid : ∀ row ∈ rows, row ≠ []) :
    [10].intercalate rows = [] ↔ rows = [] := by
  cases rows with
  | nil => simp
  | cons x xs =>
    have nz := valid x (.head _)
    cases xs with
    | nil => simp [nz]
    | cons y ys => simp [List.intercalate_cons_cons]

theorem emit_cons {f : File} (parent : stack ≠ []) :
    emit (f :: done) = emit done ++ Line.written (sp stack) (1048576 + (emit done).length) (parse f.2).body := by
  have notRoot : sp stack ≠ 5002 := by
    have := List.length_pos_iff.mpr parent
    unfold sp; omega
  let rows := (done.reverse.map (fun g => (parse g.2).body)).filter (!·.isEmpty)
  have valid : ∀ row ∈ rows, row ≠ [] := by
    intro row mem
    have := (List.mem_filter.mp mem).2
    simpa using this
  simp only [emit,List.reverse_cons,List.map_append,List.filter_append,List.map_singleton]
  change [10].intercalate (rows ++ _) = [10].intercalate rows ++
    Line.written _ (1048576 + ([10].intercalate rows).length) _
  by_cases empty : (parse f.2).body = []
  · simp [Line.written,empty]
  · simp [Line.written,empty,notRoot,join_last,joined_empty valid]

end FormLang.Stage2.ImportsGuest.Dfs
