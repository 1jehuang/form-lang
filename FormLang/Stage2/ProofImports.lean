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
  | .ok (imports,root) => (0,imports ++ 0 :: (root ++ [0]))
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

private theorem checked_error {e} (ok : Snapshot large files)
    (h : run large files = .error e) : e.valid files := by
  cases files with
  | nil => exact (ok.nonempty rfl).elim
  | cons f fs =>
    have valid := walk_pending (rooms := 63) (path := [f.1]) (s := {})
      (files := f :: fs) (fun g hg => (ok.bytes g hg).2)
      (parse_clean (ok.bytes f (.head _)).2).2 (by simp [Requests])
    rw [run,ite_eq_left (check_iff.mpr ok)] at h
    split at h <;> try contradiction
    dsimp only at h
    split at h
    · rename_i reason found
      rw [found] at valid
      cases h; exact valid
    · rename_i s found
      rw [found] at valid
      change Requests _ s.missing at valid
      split at h
      · cases h; exact trivial
      split at h <;> try contradiction
      cases h; exact valid.batch (by assumption)

theorem bad_snapshot_iff : run large files = .error .badSnapshot ↔ ¬ Snapshot large files := by
  constructor
  · exact fun h ok => checked_error ok h
  · intro h
    cases files with
    | nil => rfl
    | cons f fs => rw [run,ite_eq_right (fun pass => h (check_iff.mp pass))]

/-- Also covers batches returned early when a depth check must be retried. -/
theorem run_batch {names} (h : run large files = .error (.batch names)) :
    Snapshot large files ∧ names ≠ [] ∧ names.Nodup ∧
    ∀ name ∈ names, identifier name = true ∧ name ∉ stems files := by
  by_cases ok : Snapshot large files
  · exact ⟨ok,checked_error ok h⟩
  · rw [bad_snapshot_iff.mpr ok] at h; cases h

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

/-- The host's code-zero width and framing checks, including empty sections.
There is no possibility of a third section or an internal terminator. -/
theorem resolve_frame (h : resolve large files = some (imports,root)) :
    let result := publish (run large files)
    result.1 = 0 ∧ result.2.splitOn 0 = [imports,root,[]] ∧
      2 ≤ result.2.length ∧ result.2.length ≤ budget large + 2 := by
  have ok := resolve_iff.mp h
  obtain ⟨size,left,right⟩ := ok.bounds
  have cap := ok.snapshot.total
  rw [run_iff.mpr ok]
  simp only [publish,List.splitOn_append_cons_self_of_not_mem left.no_nul,
    List.splitOn_append_cons_self_of_not_mem right.no_nul,List.splitOn_nil,
    List.length_append,List.length_cons,List.length_nil,true_and]
  exact ⟨by omega,by omega⟩

theorem publish_iff : resolve large files = some (imports,root) ↔
    (publish (run large files)).1 = 0 ∧
    (publish (run large files)).2.splitOn 0 = [imports,root,[]] := by
  constructor
  · intro h
    exact ⟨(resolve_frame h).1,(resolve_frame h).2.1⟩
  · rintro ⟨code,fields⟩
    cases found : run large files with
    | error e => rw [found] at code; cases e <;> contradiction
    | ok result =>
      obtain ⟨i,r⟩ := result
      have h := resolve_iff.mpr (run_iff.mp found)
      rw [(resolve_frame h).2.1] at fields
      simp only [List.cons.injEq] at fields
      rwa [←fields.1,←fields.2.1]

namespace Cases
open ProofSource (ascii)

private def file (name src : String) : File := (ascii name, ascii src)

theorem shared : resolve false
    [file "R" "import A\r\nimport B\nimport A\n r", file "B" "import _\nb",
     file "_" "def d # c\r  x", file "A" "import _\n  a"] =
    some (ascii "def d x\na\nb",ascii "r") := by decide +kernel

theorem bypass_and_empty :
    resolve true [file "R-1" " F\r\n"] = some ([],ascii " F\r\n") ∧
    resolve true [file "R" "import A", file "A" "#"] = some ([],[]) := by decide +kernel

theorem stops :
    publish (run false [file "R" "import A\nimport B\nimport A"]) = (1,[65,0,66,0]) ∧
    publish (run false [file "R" "def a\n  import X"]) = (2,[]) ∧
    publish (run false [file "R" "import R\nimport -"]) = (3,[]) ∧
    publish (run false [file "R" "F", file "1X" "F"]) = (5,[]) ∧
    resolve true [([82],[70,0])] = none ∧ resolve true [([82],[256])] = none := by decide +kernel

end Cases

end FormLang.Stage2.ProofImports
