import FormLang.Stage2.ProofImportsSnapshot

/-! Resolution of a root and its siblings at the `bootstrap/imports.form`
interface. Assume an immutable list of `(stem, source)` pairs, root first,
represented by `frame` (one cell per byte, NUL after each field and a final
NUL), and the indicated arena selector. `run` models one invocation. It does
not establish file reads, a host's response to missing names, execution of
the guest loops/trie or the subsequent `module.form` declaration checks. -/
namespace FormLang.Stage2.ProofImports
open ProofJobs

/-- Root Sys sources bypass line normalization, but not snapshot validation.
For all other sources the root's own text is a separate final section. -/
def run (large : Bool) : List File → Except Stop (Cells × Cells)
  | [] => .error .badSnapshot
  | f :: fs =>
    if check large (f :: fs) then
      if rawSys f.2 then .ok ([],f.2) else
      let p := parse f.2
      match walk (f :: fs) 63 [f.1] {} p.refs with
      | .error e => .error e
      | .ok s =>
        if p.bad then .error .badImport
        else if s.missing.isEmpty then .ok (emit s.done,p.body)
        else .error (.batch s.missing.reverse)
    else .error .badSnapshot

/-- Status and published cells, including terminators. Only success and a
batch of missing names publish a nonempty frame. -/
def publish : Except Stop (Cells × Cells) → Nat × Cells
  | .ok (imports,root) => (0,imports ++ 0 :: root ++ [0])
  | .error (.batch names) => (1,names.flatMap (· ++ [0]))
  | .error .badImport => (2,[])
  | .error .cycle => (3,[])
  | .error .depth => (4,[])
  | .error .badSnapshot => (5,[])

/-- Only a completed snapshot produces sections. Neither includes a NUL. -/
def resolve (large : Bool) (files : List (List Nat × List Nat)) :
    Option (List Nat × List Nat) := (run large files).toOption

/-- Success specified using the checked file list and a derivation of DFS
postorder, without hypotheses about `run`, output bounds or guest verdicts. -/
inductive Resolved (large : Bool) : List File → Cells → Cells → Prop where
  | sys {f fs} : Snapshot large (f :: fs) → rawSys f.2 = true →
      Resolved large (f :: fs) [] f.2
  | dfs {f fs post} : Snapshot large (f :: fs) → rawSys f.2 = false →
      (parse f.2).bad = false → Walk (f :: fs) [f.1] [] (parse f.2).refs post →
      Resolved large (f :: fs) (emit post) (parse f.2).body

variable {large : Bool} {files : List File} {imports root : Cells}

theorem run_iff : run large files = .ok (imports,root) ↔ Resolved large files imports root := by
  constructor
  · intro h
    cases files with
    | nil => contradiction
    | cons f fs =>
      rw [run] at h
      split at h <;> try contradiction
      rename_i checked
      have ok := check_iff.mp checked
      split at h
      · cases h; exact .sys ok (by assumption)
      rename_i normal
      dsimp only at h
      split at h <;> try contradiction
      rename_i s found
      split at h <;> try contradiction
      rename_i good
      split at h <;> try contradiction
      rename_i empty
      obtain ⟨post,missing⟩ := s
      have e : missing = [] := List.isEmpty_iff.mp empty
      subst missing
      cases h
      exact .dfs ok (by simpa using normal) (by simpa using good)
        ((walk_iff ok.unique rfl).mp found)
  · intro h
    cases h with
    | sys ok bypass => rw [run,ite_eq_left (check_iff.mpr ok),ite_eq_left bypass]
    | dfs ok normal good w =>
      have found := (walk_iff (rooms := 63) ok.unique (path := [_]) rfl).mpr w
      rw [run,ite_eq_left (check_iff.mpr ok),ite_eq_right (by simp [normal])]
      dsimp only
      rw [found]
      simp [good]

theorem resolve_iff : resolve large files = some (imports,root) ↔
    Resolved large files imports root := by
  rw [←run_iff,resolve]
  cases run large files <;> simp [Except.toOption]

theorem resolve_none_iff : resolve large files = none ↔
    ¬ ∃ imp body, Resolved large files imp body := by
  simp only [←resolve_iff]
  cases resolve large files with
  | none => simp
  | some pair => cases pair; simp

theorem Resolved.snapshot (h : Resolved large files imports root) : Snapshot large files := by
  cases h with
  | sys ok _ | dfs ok _ _ _ => exact ok

/-- Reordering siblings or adding unrelated files cannot change successful
output provided the resulting *whole* snapshot still passes admission. -/
theorem resolve_extend {f fs more} (h : resolve large (f :: fs) = some (imports,root))
    (sub : fs ⊆ more) (ok : Snapshot large (f :: more)) :
    resolve large (f :: more) = some (imports,root) := by
  apply resolve_iff.mpr
  cases resolve_iff.mp h with
  | sys _ bypass => exact .sys ok bypass
  | dfs _ normal good w => exact .dfs ok normal good (w.weaken (List.cons_subset_cons _ sub))

theorem Resolved.bounds (h : Resolved large files imports root) :
    imports.length + root.length ≤ raw files ∧ Bytes imports ∧ Bytes root := by
  cases h with
  | sys ok _ =>
    refine ⟨?_,by simp [Bytes],(ok.bytes _ (.head _)).2⟩
    simp [raw]
  | dfs ok _ _ w => exact w.bounds ok

theorem resolve_root_bound {large files imports root}
    (h : resolve large files = some (imports,root)) : root.length ≤ 131072 := by
  cases resolve_iff.mp h with
  | sys ok _ => exact (ok.sizes _ (.head _)).2.2.2
  | @dfs f fs post ok _ _ _ =>
    have len := parse_bounds f.2
    have cap := (ok.sizes f (.head _)).2.2.2
    omega

theorem resolve_bounds {large files imports root}
    (h : resolve large files = some (imports,root)) :
    imports.length + root.length ≤ ProofJobs.budget large ∧
    (∀ c ∈ imports, 1 ≤ c ∧ c ≤ 255) ∧ (∀ c ∈ root, 1 ≤ c ∧ c ≤ 255) := by
  have done := resolve_iff.mp h
  exact ⟨Nat.le_trans done.bounds.1 done.snapshot.total,done.bounds.2⟩

end FormLang.Stage2.ProofImports
