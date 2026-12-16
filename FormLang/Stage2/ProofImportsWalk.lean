import FormLang.Stage2.ProofImportsScan

/-! The DFS of `bootstrap/imports.form`. Association-list lookup models the
snapshot trie. The active path models state 1, and completed files together
with already requested names model state 2. -/
namespace FormLang.Stage2.ProofImports
open ProofJobs

abbrev File := Cells × Cells

def stems (files : List File) := files.map Prod.fst

inductive Stop where
  | batch (names : List Cells)
  | badImport
  | cycle
  | depth
  | badSnapshot
  deriving DecidableEq

/-- Both lists in reverse insertion order. The root is active throughout
and is never added to `done`. -/
structure State where
  done : List File := []
  missing : List Cells := []

/-- `rooms` counts unused stack frames, *not* unused files. A reference to
an already completed file at depth 64 succeeds. An earlier missing name
could change the order, so a batch then takes priority over a depth error. -/
private def visit (files : List File) (rooms : Nat) (path : List Cells)
    (s : State) (name : Cells) : Except Stop State :=
  if name ∈ path then .error .cycle
  else if name ∈ stems s.done ∨ name ∈ s.missing then .ok s
  else match rooms with
    | 0 => .error (if s.missing.isEmpty then .depth else .batch s.missing.reverse)
    | n+1 =>
      match files.lookup name with
      | none => .ok { s with missing := name :: s.missing }
      | some src => do
        let t ← (parse src).refs.foldlM (visit files n (name :: path)) s
        if (parse src).bad then .error .badImport
        else .ok { t with done := (name,src) :: t.done }

def walk (files : List File) (rooms : Nat) (path : List Cells) (s : State)
    (refs : List Cells) : Except Stop State :=
  refs.foldlM (visit files rooms path) s

/-- Declarative postorder. `Walk files path before refs after` processes the
references left to right. The stacks `before` and `after` contain complete
files, most recent first. A fresh file is inserted only after *all* of its
references, and an active ancestor is never an eligible dependency. -/
inductive Walk (files : List File) : List Cells → List File → List Cells → List File → Prop where
  | nil {path prev} : Walk files path prev [] prev
  | skip {path prev name refs post} : name ∉ path → name ∈ stems prev →
      Walk files path prev refs post → Walk files path prev (name :: refs) post
  | add {path prev name refs src mid post} : name ∉ path → name ∉ stems prev →
      path.length < 64 → (name,src) ∈ files → (parse src).bad = false →
      Walk files (name :: path) prev (parse src).refs mid →
      Walk files path ((name,src) :: mid) refs post →
      Walk files path prev (name :: refs) post

private theorem bind_ok {r : Except Stop State} {f : State → Except Stop State} {s} :
    (r >>= f) = .ok s ↔ ∃ t, r = .ok t ∧ f t = .ok s := by
  cases r <;> simp [Bind.bind, Except.bind]

private theorem lookup_mem {files : List File} {name src}
    (h : files.lookup name = some src) : (name,src) ∈ files := by
  obtain ⟨l,r,rfl,_⟩ := List.lookup_eq_some_iff.mp h
  simp

private theorem lookup_file {files : List File} {name src} (uniq : (stems files).Nodup)
    (h : (name,src) ∈ files) : files.lookup name = some src := by
  induction files with
  | nil => contradiction
  | cons f fs ih =>
    obtain ⟨absent,rest⟩ := List.nodup_cons.mp uniq
    rcases List.mem_cons.mp h with rfl | tail
    · exact List.lookup_cons_self
    · obtain ⟨k,v⟩ := f
      have ne : name ≠ k := fun e => absent (List.mem_map.mpr ⟨_,tail,e⟩)
      rw [List.lookup_cons,beq_eq_false_iff_ne.mpr ne]
      exact ih rest tail

-- In particular a missing name can never disappear on the way to success.
private theorem walk_sound {files rooms path s refs post} (cap : rooms + path.length = 64)
    (ok : walk files rooms path s refs = .ok ⟨post,[]⟩) :
    s.missing = [] ∧ Walk files path s.done refs post := by
  unfold walk at ok
  induction rooms using Nat.strongRecOn generalizing path s refs post with
  | ind rooms child =>
    induction refs generalizing s post with
    | nil => cases ok; exact ⟨rfl,.nil⟩
    | cons name refs next =>
      rw [List.foldlM_cons] at ok
      obtain ⟨t,first,rest⟩ := bind_ok.mp ok
      obtain ⟨empty,tail⟩ := next rest
      rw [visit.eq_def] at first
      split at first <;> try contradiction
      rename_i outside
      split at first
      · rename_i seen
        cases first
        exact ⟨empty,.skip outside (seen.resolve_right (by simp [empty])) tail⟩
      rename_i fresh
      split at first <;> try contradiction
      rename_i n
      split at first
      · cases first; contradiction
      rename_i src found
      obtain ⟨u,subtree,first⟩ := bind_ok.mp first
      split at first <;> try contradiction
      rename_i good
      cases first
      change u.missing = [] at empty
      obtain ⟨mid,missing⟩ := u
      dsimp only at empty
      subst missing
      obtain ⟨none,sub⟩ := child n (by omega) (path := name :: path)
        (by simp only [List.length_cons]; omega) subtree
      exact ⟨none,.add outside (fun h => fresh (.inl h)) (by omega) (lookup_mem found)
        (by simpa using good) sub tail⟩

private theorem walk_complete {files rooms path prev refs post} (uniq : (stems files).Nodup)
    (cap : rooms + path.length = 64) (w : Walk files path prev refs post) :
    walk files rooms path ⟨prev,[]⟩ refs = .ok ⟨post,[]⟩ := by
  unfold walk
  induction w generalizing rooms with
  | nil => rfl
  | skip outside seen _ tail =>
    rw [List.foldlM_cons,visit.eq_def,ite_eq_right outside,ite_eq_left (Or.inl seen)]
    exact tail cap
  | @add path prev name refs src mid post outside fresh space file good _ _ child tail =>
    cases rooms with
    | zero => omega
    | succ n =>
      have sub := child (rooms := n) (by simp only [List.length_cons]; omega)
      rw [List.foldlM_cons,visit.eq_def,ite_eq_right outside,ite_eq_right (by simp [fresh])]
      simp only [lookup_file uniq file,sub,good,Bool.false_eq_true,↓reduceIte]
      exact tail cap

/-- The bounded algorithm returns a completed stack with *no requests*
exactly for derivations of `Walk`, on a uniquely indexed snapshot. -/
theorem walk_iff {files rooms path prev refs post} (uniq : (stems files).Nodup)
    (cap : rooms + path.length = 64) :
    walk files rooms path ⟨prev,[]⟩ refs = .ok ⟨post,[]⟩ ↔ Walk files path prev refs post :=
  ⟨fun h => (walk_sound cap h).2, walk_complete uniq cap⟩

/-- Every emitted file occurs once, belongs to the snapshot, and has all
of its dependencies strictly earlier in the actual output order. -/
def Ordered (files : List File) : List File → Prop
  | [] => True
  | f :: fs => f ∈ files ∧ f.1 ∉ stems fs ∧ (parse f.2).bad = false ∧
    (parse f.2).refs ⊆ stems fs ∧ Ordered files fs

variable {files : List File} {path : List Cells} {prev : List File} {refs : List Cells}
  {post : List File}

theorem Ordered.members (h : Ordered files post) : post ⊆ files ∧ (stems post).Nodup := by
  induction post with
  | nil => simp [stems]
  | cons f fs ih =>
    obtain ⟨member,fresh,_,_,tail⟩ := h
    obtain ⟨sub,uniq⟩ := ih tail
    exact ⟨List.cons_subset.mpr ⟨member,sub⟩,List.nodup_cons.mpr ⟨fresh,uniq⟩⟩

theorem Walk.ordered (w : Walk files path prev refs post) (ok : Ordered files prev)
    (apart : ∀ x ∈ path, x ∉ stems prev) :
    Ordered files post ∧ (∀ x ∈ path, x ∉ stems post) ∧
    stems prev ⊆ stems post ∧ refs ⊆ stems post := by
  induction w with
  | nil => exact ⟨ok,apart,List.Subset.refl _,List.nil_subset _⟩
  | skip _ seen _ ih =>
    obtain ⟨order,disj,grows,closed⟩ := ih ok apart
    exact ⟨order,disj,grows,List.cons_subset.mpr ⟨grows seen,closed⟩⟩
  | @add path prev name refs src mid post outside fresh _ file good _ _ child rest =>
    obtain ⟨inner,disj,prevMid,dependencies⟩ :=
      child ok (List.forall_mem_cons.mpr ⟨fresh,apart⟩)
    obtain ⟨new,ancestors⟩ := List.forall_mem_cons.mp disj
    have sep : ∀ x ∈ path, x ∉ name :: stems mid := by
      intro x hx mem
      rcases List.mem_cons.mp mem with rfl | hm
      · exact outside hx
      · exact ancestors x hx hm
    obtain ⟨order,away,midPost,closed⟩ := rest ⟨file,new,good,dependencies,inner⟩ sep
    exact ⟨order,away,fun _ h => midPost (.tail _ (prevMid h)),
      List.cons_subset.mpr ⟨midPost (.head _),closed⟩⟩

/-- No unrelated file can be inserted: the result lies in every closed
set of names containing the starting files and the direct references. -/
theorem Walk.least (w : Walk files path prev refs post) {allowed : List Cells}
    (closed : ∀ f ∈ files, f.1 ∈ allowed → (parse f.2).refs ⊆ allowed)
    (old : stems prev ⊆ allowed) (direct : refs ⊆ allowed) : stems post ⊆ allowed := by
  induction w with
  | nil => exact old
  | skip _ _ _ ih => exact ih old (List.cons_subset.mp direct).2
  | add _ _ _ file _ _ _ child rest =>
    obtain ⟨here,later⟩ := List.cons_subset.mp direct
    exact rest (List.cons_subset.mpr ⟨here,child old (closed _ file here)⟩) later

/-- In particular the order is not a function of sibling indexing order. -/
theorem Walk.weaken (w : Walk files path prev refs post) {more : List File}
    (sub : files ⊆ more) : Walk more path prev refs post := by
  induction w with
  | nil => exact .nil
  | skip outside seen _ rest => exact .skip outside seen rest
  | add outside fresh space file good _ _ child rest =>
    exact .add outside fresh space (sub file) good child rest

/-- The guest requests only new, distinct identifiers. The host can impose
additional restrictions, e.g. available room for a `.form` suffix. -/
def Requests (files : List File) (names : List Cells) : Prop :=
  names.Nodup ∧ ∀ name ∈ names, identifier name = true ∧ name ∉ stems files

/-- Possible diagnostics after snapshot admission. -/
def Stop.valid (files : List File) : Stop → Prop
  | .badSnapshot => False
  | .batch names => names ≠ [] ∧ Requests files names
  | _ => True

theorem Requests.batch {names} (req : Requests files names) (ne : ¬ names.isEmpty = true) :
    Stop.valid files (.batch names.reverse) := by
  exact ⟨List.reverse_ne_nil_iff.mpr (by simpa using ne),
    (List.reverse_perm names).symm.nodup req.1,by simpa using req.2⟩

def Pending (files : List File) : Except Stop State → Prop
  | .ok s => Requests files s.missing
  | .error e => e.valid files

private theorem Pending.bind {result : Except Stop State} {next : State → Except Stop State}
    (ok : Pending files result) (step : ∀ s, Requests files s.missing → Pending files (next s)) :
    Pending files (result >>= next) := by
  cases result with
  | error => exact ok
  | ok s => exact step s ok

theorem walk_pending {rooms s} (bytes : ∀ f ∈ files, Bytes f.2)
    (names : ∀ x ∈ refs, identifier x = true) (req : Requests files s.missing) :
    Pending files (walk files rooms path s refs) := by
  unfold walk
  induction rooms using Nat.strongRecOn generalizing path s refs with
  | ind rooms child =>
    induction refs generalizing s with
    | nil => exact req
    | cons name refs next =>
      obtain ⟨head,tail⟩ := List.forall_mem_cons.mp names
      rw [List.foldlM_cons]
      refine Pending.bind ?_ (fun _ ok => next tail ok)
      rw [visit.eq_def]
      split
      · exact trivial
      split
      · exact req
      rename_i fresh
      split
      · split
        · exact trivial
        · exact req.batch (by assumption)
      rename_i n
      split
      · rename_i miss
        have absent : name ∉ stems files := by
          intro h
          obtain ⟨f,hf,eq⟩ := List.mem_map.mp h
          exact (bne_iff_ne.mp (List.lookup_eq_none_iff.mp miss f hf)) eq.symm
        exact ⟨List.nodup_cons.mpr ⟨fun h => fresh (.inr h),req.1⟩,
          List.forall_mem_cons.mpr ⟨⟨head,absent⟩,req.2⟩⟩
      rename_i src found
      have sub := (parse_clean (bytes _ (lookup_mem found))).2
      refine Pending.bind (child n (by omega) sub req) ?_
      intro t ht
      split
      · exact trivial
      · exact ht

end FormLang.Stage2.ProofImports
