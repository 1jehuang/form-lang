import FormLang.Stage2.ProofImports

/-! The two sections may be rejoined with a line feed for the term job.
Charge that cell to the unused separator of a DFS traversal. If there are
no siblings, the root alone fits the smaller, per-file bound. -/
namespace FormLang.Stage2.ProofImports
open ProofJobs

theorem Resolved.spare {files : List File} {imp root : Cells}
    (h : Resolved true files imp root) : imp.length + root.length < 786432 := by
  have len := resolve_root_bound (resolve_iff.mpr h)
  cases h with
  | sys => simp; omega
  | @dfs f fs post snap _ _ walk =>
    by_cases empty : post = []
    · subst post
      change 0 + (parse f.2).body.length < 786432
      omega
    have cap : raw (f :: fs) ≤ 786432 := snap.total
    have room := (walk.charged snap).1
    rw [ite_eq_right empty] at room
    omega

end FormLang.Stage2.ProofImports
