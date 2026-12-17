import FormLang.Stage2.ProofImports

/-! Row boundaries at the resolver's output, before `module.form` checks
its input. Raw Sys preserves even trailing line breaks. Its entire root is
ordinary, so none of those rows enter the declaration scanner. -/
namespace FormLang.Stage2.ProofImports
open ProofJobs
open ProofSource (rows ordinary declaration token ascii opcode)

private theorem intercalate_rows {bs : List Cells} (ne : bs ≠ [])
    (ok : ∀ b ∈ bs, ∀ r ∈ b.splitOn 10, r ≠ []) :
    ∀ r ∈ ([10].intercalate bs).splitOn 10, r ≠ [] := by
  induction bs with
  | nil => contradiction
  | cons b bs ih =>
    obtain ⟨first,rest⟩ := List.forall_mem_cons.mp ok
    cases bs with
    | nil => simpa only [List.intercalate_singleton] using first
    | cons c cs =>
      rw [List.intercalate_cons_cons,List.append_assoc,List.singleton_append,
        List.splitOn_append_cons_self]
      exact List.forall_mem_append.mpr ⟨first,ih (by simp) rest⟩

/-- Emission discards empty file bodies before inserting separators. -/
theorem emit_rows (post : List File) : ∀ r ∈ rows (emit post), r ≠ [] := by
  by_cases empty : emit post = []
  · simp [empty,rows]
  rw [rows,ite_eq_right (mt List.isEmpty_iff.mp empty),emit]
  apply intercalate_rows
  · intro eq
    apply empty
    rw [emit,eq]
    rfl
  · intro b hb
    obtain ⟨member,ne⟩ := List.mem_filter.mp hb
    obtain ⟨f,_,rfl⟩ := List.mem_map.mp member
    simp only [Bool.not_eq_true'] at ne
    simpa only [rows,ne,Bool.false_eq_true,↓reduceIte] using parse_rows f.2

/-- Both declaration keywords contain a lowercase `e`, which is neither
whitespace nor a Sys opcode. No restriction on the spacing is needed. -/
theorem rawSys_ordinary {src : Cells} (raw : rawSys src = true) :
    ∀ r ∈ rows src, ordinary r = true := by
  have good := List.all_eq_true.mp (Bool.and_eq_true_iff.mp raw).2
  intro r mem
  have key : (token r).Sublist r := List.takeWhile_sublist _
  have miss : 101 ∉ token r := fun hit => (by decide : (white 101 || opcode 101) ≠ true)
    (good 101 ((key.trans (row_sublist mem)).subset hit))
  have notDef : token r ≠ ascii "def" := fun eq => miss (by rw [eq]; decide)
  have notTheorem : token r ≠ ascii "theorem" := fun eq => miss (by rw [eq]; decide)
  simp [ordinary,declaration,notDef,notTheorem]

variable {large : Bool} {files : List File} {imp root : Cells}

/-- The two ranges traversed as declarations have no empty rows, even when
some declaration fails to parse. This uses only successful resolution. -/
theorem Resolved.rows_nonempty (h : Resolved large files imp root) :
    (∀ l ∈ rows imp, l ≠ []) ∧ (∀ l ∈ (rows root).dropWhile ordinary, l ≠ []) := by
  cases h with
  | sys _ raw =>
    have empty := List.dropWhile_append_of_pos (l₂ := []) (rawSys_ordinary raw)
    simp only [List.append_nil,List.dropWhile_nil] at empty
    rw [empty]
    simp [rows]
  | @dfs f fs post _ _ _ _ =>
    exact ⟨emit_rows post,fun l mem => parse_rows f.2 l ((List.dropWhile_sublist _).subset mem)⟩

theorem Resolved.root_bound (h : Resolved large files imp root) : root.length ≤ 131072 :=
  resolve_root_bound (resolve_iff.mpr h)

theorem Resolved.root_row_bound (h : Resolved large files imp root) :
    ∀ l ∈ rows root, l.length ≤ 131072 := fun _ mem =>
  Nat.le_trans (row_sublist mem).length_le h.root_bound

end FormLang.Stage2.ProofImports
