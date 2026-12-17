import FormLang.Stage2.ProofInboxLoop

/-! A checked resolver snapshot alone may contain unrelated files. Prove
that the hosted request loop cannot acquire any such file. The proof uses
actual `walk` error exits, including batches published on a depth retry. -/
namespace FormLang.Stage2.ProofInbox
open Artifact (codes)
open ProofImports ProofJobs

variable {P : Cells → Prop} {fs files : List File} {names : List Cells}

private def Follows (files : List File) (P : Cells → Prop) : Prop :=
  ∀ f ∈ files, P f.1 → ∀ n ∈ (parse f.2).refs, P n

private def Within (P : Cells → Prop) : Except Stop State → Prop
  | .ok s => ∀ n ∈ s.missing, P n
  | .error (.batch names) => ∀ n ∈ names, P n
  | .error _ => True

private theorem Within.bind {r : Except Stop State} {k : State → Except Stop State}
    (h : Within P r) (next : ∀ s, (∀ n ∈ s.missing, P n) → Within P (k s)) :
    Within P (r >>= k) := by
  cases r with
  | error => exact h
  | ok s => exact next s h

-- Definitional equation of the public walk, exposing a single visit.
private theorem walk_cons (files : List File) (rooms : Nat) (path : List Cells)
    (s : State) (name : Cells) (refs : List Cells) :
    walk files rooms path s (name :: refs) =
      ((if name ∈ path then .error .cycle
        else if name ∈ stems s.done ∨ name ∈ s.missing then .ok s
        else match rooms with
          | 0 => .error (if s.missing.isEmpty then .depth else .batch s.missing.reverse)
          | n+1 =>
            match files.lookup name with
            | none => .ok { s with missing := name :: s.missing }
            | some src => do
              let t ← walk files n (name :: path) s (parse src).refs
              if (parse src).bad then .error .badImport
              else .ok { t with done := (name,src) :: t.done } : Except Stop State) >>=
        fun t => walk files rooms path t refs) := by
  cases rooms <;> rfl

private theorem walk_within {rooms path s refs} (closed : Follows files P)
    (old : ∀ n ∈ s.missing, P n) (direct : ∀ n ∈ refs, P n) :
    Within P (walk files rooms path s refs) := by
  induction rooms using Nat.strongRecOn generalizing path s refs with
  | ind rooms child =>
    induction refs generalizing s with
    | nil => exact old
    | cons name refs next =>
      obtain ⟨head,tail⟩ := List.forall_mem_cons.mp direct
      rw [walk_cons]
      refine Within.bind ?_ (fun _ here => next here tail)
      split
      · exact trivial
      split
      · exact old
      split
      · split
        · exact trivial
        · exact fun n hn => old n (List.mem_reverse.mp hn)
      rename_i n
      split
      · exact List.forall_mem_cons.mpr ⟨head,old⟩
      rename_i src lookup
      have member : (name,src) ∈ files := by
        obtain ⟨l,r,rfl,_⟩ := List.lookup_eq_some_iff.mp lookup
        simp
      refine Within.bind (child n (by omega) old (closed _ member head)) ?_
      intro t ht
      split
      · exact trivial
      · exact ht

private theorem batch_within (h : run true files = .error (.batch names))
    (closed : Follows files P) (old : ∀ f ∈ files, P f.1) : ∀ n ∈ names, P n := by
  cases files with
  | nil => cases h
  | cons f fs =>
    have inside := walk_within (rooms := 63) (path := [f.1]) (s := {}) closed
      (by simp) (closed f (.head _) (old f (.head _)))
    have checked := check_iff.mpr (run_batch h).1
    rw [run,ite_eq_left checked] at h
    split at h <;> try contradiction
    dsimp only at h
    split at h
    · rename_i e found
      rw [found] at inside
      cases h; exact inside
    · rename_i s found
      rw [found] at inside
      split at h
      · cases h
      split at h <;> try contradiction
      cases h
      exact fun n hn => inside n (List.mem_reverse.mp hn)

/-- Even a depth-retry batch only names imports present in the current
snapshot. No hypothesis about the next read or the final closure is needed. -/
theorem batch_refs (h : run true files = .error (.batch names)) :
    names ⊆ files.flatMap (fun f => (parse f.2).refs) := by
  let P := fun n => n ∈ stems files ∨ n ∈ files.flatMap (fun f => (parse f.2).refs)
  have closed : Follows files P := fun f hf _ n hn =>
    .inr (List.mem_flatMap.mpr ⟨f,hf,hn⟩)
  have inside := batch_within h closed (fun f hf => .inl (List.mem_map.mpr ⟨f,hf,rfl⟩))
  intro n hn
  exact (inside n hn).resolve_left ((run_batch h).2.2.2 n hn).2

variable {obs : Observations} {dir path : Path} {out : Option (List File)} {f : File}

private theorem trace_least (h : Trace obs dir fs out) (eq : out = some files)
    (closed : Follows files P) (old : ∀ g ∈ fs, P g.1) : ∀ g ∈ files, P g.1 := by
  induction h with
  | done => cases eq; exact old
  | reject => contradiction
  | @retry fs more out batch later ih =>
    obtain ⟨tail,full,_⟩ := (later.result eq).2
    have localEdges : Follows fs P := by
      intro g hg
      apply closed g
      rw [full]; exact List.mem_append_left _ (List.mem_append_left _ hg)
    have step := batch_within batch.requested localEdges old
    exact ih eq (List.forall_mem_append.mpr
      ⟨old,fun g hg => step g.1 (List.mem_map.mpr ⟨g,hg,rfl⟩)⟩)

/-- No unreachable names. This holds for arbitrary predicates, not just
finite lists of allowed names. -/
theorem load_least (h : load obs path = some (f :: fs)) (root : P f.1)
    (closed : ∀ g ∈ f :: fs, P g.1 → ∀ n ∈ (parse g.2).refs, P n) :
    ∀ g ∈ f :: fs, P g.1 := by
  obtain ⟨r,src,_,trace⟩ := load_iff.mp h
  obtain ⟨more,eq,_⟩ := (trace.result rfl).2
  apply trace_least trace rfl closed
  rw [List.forall_mem_singleton,←(List.cons.inj eq).1]; exact root

private theorem ordered_refs {post} (h : Ordered files post) :
    ∀ g ∈ post, (parse g.2).refs ⊆ stems post := by
  induction post with
  | nil => simp
  | cons f post ih =>
    obtain ⟨_,_,_,direct,tail⟩ := h
    intro g hg n hn
    rcases List.mem_cons.mp hg with rfl | later
    · exact .tail _ (direct hn)
    · exact .tail _ (ih tail g later hn)

private theorem same_stem {g : File} (unique : (stems files).Nodup)
    (left : f ∈ files) (right : g ∈ files) (same : f.1 = g.1) : f = g := by
  obtain ⟨i,hi,rfl⟩ := List.getElem_of_mem left
  obtain ⟨j,hj,rfl⟩ := List.getElem_of_mem right
  have pos : i = j := unique.getElem_inj (hi := by simpa [stems] using hi)
    (hj := by simpa [stems] using hj) |>.mp (by simpa [stems])
  subst j; rfl

private theorem unique_files (h : (stems files).Nodup) : files.Nodup :=
  List.Pairwise.of_map Prod.fst (fun _ _ ne eq => ne (congrArg Prod.fst eq)) h

-- Restrict the closed set to the resolver's **actual** completed stack.
private theorem post_perm {post} (h : load obs path = some (f :: fs))
    (snap : Snapshot true (f :: fs)) (w : Walk (f :: fs) [f.1] [] (parse f.2).refs post) :
    fs.Perm post := by
  obtain ⟨order,disj,_,direct⟩ := w.ordered trivial (by simp [stems])
  obtain ⟨members,unique⟩ := order.members
  have sub : f :: post ⊆ f :: fs := List.cons_subset.mpr ⟨.head _,members⟩
  have pick {g : File} (hg : g ∈ f :: fs) (name : g.1 ∈ stems (f :: post)) : g ∈ f :: post := by
    obtain ⟨x,hx,same⟩ := List.mem_map.mp name
    rwa [←same_stem snap.unique (sub hx) hg same]
  have closed : Follows (f :: fs) (· ∈ stems (f :: post)) := by
    intro g hg name n hn
    rcases List.mem_cons.mp (pick hg name) with rfl | later
    · exact .tail _ (direct hn)
    · exact .tail _ (ordered_refs order g later hn)
  have all := load_least (P := (· ∈ stems (f :: post))) h (.head _) closed
  have uniq : (stems (f :: post)).Nodup := List.nodup_cons.mpr ⟨disj _ (.head _),unique⟩
  apply List.Perm.cons_inv (a := f)
  apply (List.perm_ext_iff_of_nodup (unique_files snap.unique) (unique_files uniq)).mpr
  exact fun g => ⟨fun hg => pick hg (all g hg),fun hg => sub hg⟩

theorem load_sys (h : load obs path = some (f :: fs)) (sys : rawSys f.2 = true) : fs = [] := by
  obtain ⟨r,src,first,trace⟩ := load_iff.mp h
  obtain ⟨_,eq,_⟩ := (trace.result rfl).2
  have root := (List.cons.inj eq).1
  rw [root] at sys
  cases trace with
  | done => rfl
  | retry batch _ =>
    have asked := batch.requested
    rw [run,ite_eq_left (check_iff.mpr first.snapshot),ite_eq_left sys] at asked
    contradiction

/-- The read order may differ from postorder, but every sibling is visited
exactly once, including those emitting empty text. The bypass has only a root. -/
theorem load_complete (h : load obs path = some (f :: fs)) :
    (rawSys f.2 = true ∧ fs = [] ∧ resolve true (f :: fs) = some ([],f.2)) ∨
    (rawSys f.2 = false ∧ (parse f.2).bad = false ∧ ∃ post, fs.Perm post ∧
      Ordered (f :: fs) post ∧ (parse f.2).refs ⊆ stems post ∧
      resolve true (f :: fs) = some (emit post,(parse f.2).body)) := by
  obtain ⟨imp,root,result⟩ := load_resolve h
  cases resolve_iff.mp result with
  | sys _ sys => exact .inl ⟨sys,load_sys h sys,result⟩
  | dfs snap normal good w =>
    obtain ⟨order,_,_,direct⟩ := w.ordered trivial (by simp [stems])
    exact .inr ⟨normal,good,_,post_perm h snap w,order,direct,result⟩

/-- The input is exactly the least root-containing import-closed set. The
raw Sys branch bypasses import parsing, so has no edges. -/
theorem load_closure {name} (h : load obs path = some (f :: fs)) :
    name ∈ stems (f :: fs) ↔ ∀ Q : Cells → Prop, Q f.1 →
      (rawSys f.2 = false → ∀ g ∈ f :: fs, Q g.1 → ∀ n ∈ (parse g.2).refs, Q n) → Q name := by
  constructor
  · intro mem Q root closed
    cases sys : rawSys f.2 with
    | true =>
      rw [load_sys h sys] at mem
      exact (List.mem_singleton.mp mem).symm ▸ root
    | false =>
      obtain ⟨g,hg,rfl⟩ := List.mem_map.mp mem
      exact load_least h root (closed sys) g hg
  · intro all
    apply all (· ∈ stems (f :: fs)) (.head _)
    intro normal g hg _ n hn
    rcases load_complete h with ⟨sys,_⟩ | ⟨_,_,post,perm,order,direct,_⟩
    · simp [normal] at sys
    have dep : n ∈ stems post := by
      rcases List.mem_cons.mp hg with rfl | later
      · exact direct hn
      · exact ordered_refs order g (perm.mem_iff.mp later) hn
    exact .tail _ ((perm.map Prod.fst).mem_iff.mpr dep)

/-- No two read paths are byte-identical, even when the root itself is a
legal import identifier. This does not claim distinct underlying inodes. -/
theorem load_distinct (h : load obs path = some files) (dir : Path) :
    ((stems files).map (sibling dir)).Nodup := by
  obtain ⟨_,_,_,_,_,_,snap⟩ := load_observed h
  have inverse (name) (hn : name ∈ stems files) : codes (name.map Nat.toUInt8) = name := by
    obtain ⟨f,hf,rfl⟩ := List.mem_map.mp hn
    rw [codes,List.map_map]
    exact List.map_congr_left (g := id) (fun c hc => UInt8.toNat_ofNat_of_lt'
      (by have := (snap.bytes f hf).1 c hc; change c < 256; omega)) |>.trans (List.map_id _)
  apply List.pairwise_map.mpr
  refine List.Pairwise.imp_of_mem ?_ snap.unique
  intro a b ha hb ne eq
  have same := List.append_cancel_right (List.append_cancel_left eq)
  exact ne (by rw [←inverse a ha,same,inverse b hb])

/-- Reachability computed from the directory alone, not from a candidate
snapshot. A reached name need not exist: no lookup of the **target** is a
premise of `imported`. Raw Sys roots generate no edges. -/
inductive Reachable (world : Path → Option Artifact.Bytes) (r : Root) : Cells → Prop where
  | start : Reachable world r (codes r.stem)
  | imported {parent name root text} : Reachable world r parent →
      (world (sibling r.dir (codes r.stem))).map codes = some root → rawSys root = false →
      (world (sibling r.dir parent)).map codes = some text → name ∈ (parse text).refs →
      Reachable world r name

/-- The list contains every reachable name, only those names, and the full
bytes of the corresponding stable entry. No input graph is provided. -/
theorem load_world {world} (stable : Stable obs world) (h : load obs path = some files) :
    ∃ r, Root.Valid path r ∧ (∀ n, Reachable world r n ↔ n ∈ stems files) ∧
      ∀ f ∈ files, (world (sibling r.dir f.1)).map codes = some f.2 := by
  obtain ⟨r,src,more,ok,rfl,reads⟩ := load_directory stable h
  refine ⟨r,ok,?_,reads⟩
  have first := reads _ (.head _)
  intro n
  constructor
  · intro reach
    induction reach with
    | start => exact .head _
    | @imported parent name root text _ got normal read dep ih =>
      obtain ⟨g,hg,rfl⟩ := List.mem_map.mp ih
      have rootEq : root = src := Option.some.inj (got.symm.trans first)
      have textEq : text = g.2 := Option.some.inj (read.symm.trans (reads g hg))
      subst root text
      apply (load_closure h).mpr
      intro Q seed closed
      exact closed normal g hg ((load_closure h).mp ih Q seed closed) name dep
  · intro mem
    apply (load_closure h).mp mem (Reachable world r) .start
    intro normal g hg reached name dep
    exact .imported reached first normal (reads g hg) dep

end FormLang.Stage2.ProofInbox
