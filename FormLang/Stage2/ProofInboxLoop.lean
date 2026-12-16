import FormLang.Stage2.ProofInboxBatch

/-! Iteration of the hosted `.form` branch of `bootstrap/compile.form` up to
`resolved`. Input kinds 1..4 or 6..9 use the same large arena. Model the
resolver by `ProofImports.run` with its framing and status interface, **not**
a claim of execution of the guest trie, device reset or host instructions.
The caller supplies the path/OS observations described in `ProofInboxRead`.
Only the list of accepted files crosses this boundary, never an attestation
or producer verdict. -/
namespace FormLang.Stage2.ProofInbox
open Artifact (codes)
open ProofImports ProofJobs

/-- Every call except the final one consumes at least one aggregate byte.
The extra call matters: zero `left` still permits a completed resolution. -/
def loop (obs : Observations) (dir : Path) : Nat → Cursor → Option (List File)
  | 0, _ => none
  | fuel + 1, s =>
    match step obs dir s with
    | some .done => some s.files
    | some (.retry t) => loop obs dir fuel t
    | none => none

/-- A normal root and the exact immutable sibling closure, root first. -/
def load (obs : Observations) (path : Path) : Option (List File) := do
  let (dir,s) ← readRoot obs path
  loop obs dir (s.left + 1) s

/-- Fuel-free specification, including failure after any number of retries.
`reject` includes a bad import, cycle, depth failure, bad snapshot or any
incomplete or inadmissible answer to a requested batch. -/
inductive Trace (obs : Observations) (dir : Path) : List File → Option (List File) → Prop where
  | done {fs imp root} : Resolved true fs imp root → Trace obs dir fs (some fs)
  | reject {fs} : (¬ ∃ imp root, Resolved true fs imp root) →
      (¬ ∃ more, Batch obs dir fs more) → Trace obs dir fs none
  | retry {fs more out} : Batch obs dir fs more → Trace obs dir (fs ++ more) out →
      Trace obs dir fs out

variable {obs : Observations} {path dir : Path} {fs files : List File} {out : Option (List File)}

theorem step_none_iff (ok : Fits fs) : step obs dir (cursor fs) = none ↔
    (¬ ∃ imp root, Resolved true fs imp root) ∧ ¬ ∃ more, Batch obs dir fs more := by
  rw [Option.eq_none_iff_forall_ne_some]
  constructor
  · intro no
    exact ⟨fun done => no _ ((step_iff ok).mpr (.inl ⟨rfl,done⟩)),
      fun ⟨more,batch⟩ => no _ ((step_iff ok).mpr (.inr ⟨more,batch,rfl⟩))⟩
  · rintro ⟨fail,stuck⟩ a yes
    rcases (step_iff ok).mp yes with ⟨_,done⟩ | ⟨more,batch,_⟩
    · exact fail done
    · exact stuck ⟨more,batch⟩

/-- A missing observation, oversized identifier/path or bad descriptor on
any requested name rejects the entire batch. No prefix can be returned. -/
theorem reject_request {names name} (ok : Fits fs) (asked : run true fs = .error (.batch names))
    (mem : name ∈ names) (bad : ¬ ∃ src, Allowed obs dir (name,src)) :
    step obs dir (cursor fs) = none := by
  apply (step_none_iff ok).mpr
  constructor
  · rintro ⟨imp,root,done⟩
    rw [run_iff.mpr done] at asked; contradiction
  · rintro ⟨more,batch⟩
    have eq := batch.requested
    rw [asked] at eq
    cases eq
    obtain ⟨⟨n,src⟩,member,rfl⟩ := List.mem_map.mp mem
    exact bad ⟨src,batch.allowed _ member⟩

/-- Exact for *both* outcomes: the recursion bound cannot turn any live
retry into a rejection, and the specification makes no fuel assumption. -/
theorem loop_iff {fuel} (ok : Fits fs) (enough : (cursor fs).left < fuel) :
    loop obs dir fuel (cursor fs) = out ↔ Trace obs dir fs out := by
  induction fuel generalizing fs with
  | zero => omega
  | succ n ih =>
    rw [loop]
    constructor
    · intro yes
      cases found : step obs dir (cursor fs) with
      | none =>
        rw [found] at yes
        cases yes
        exact .reject ((step_none_iff ok).mp found).1 ((step_none_iff ok).mp found).2
      | some a =>
        rw [found] at yes
        rcases (step_iff ok).mp found with ⟨rfl,imp,root,done⟩ | ⟨more,batch,rfl⟩
        · cases yes; exact .done done
        · exact .retry batch ((ih batch.fits (by have := batch.progress; omega)).mp yes)
    · intro trace
      cases trace with
      | done done =>
        rw [(step_iff ok).mpr (.inl ⟨rfl,_,_,done⟩)]
        rfl
      | reject fail stuck => rw [(step_none_iff ok).mpr ⟨fail,stuck⟩]
      | retry batch later =>
        rw [(step_iff ok).mpr (.inr ⟨_,batch,rfl⟩)]
        exact (ih batch.fits (by have := batch.progress; omega)).mpr later

theorem load_iff : load obs path = some files ↔
    ∃ r src, First obs path r src ∧ Trace obs r.dir [(codes r.stem,src)] (some files) := by
  constructor
  · intro yes
    obtain ⟨⟨dir,s⟩,read,loop⟩ := Option.bind_eq_some_iff.mp yes
    obtain ⟨r,src,first,rfl,rfl⟩ := readRoot_iff.mp read
    exact ⟨r,src,first,(loop_iff first.fits (Nat.lt_succ_self _)).mp loop⟩
  · rintro ⟨r,src,first,trace⟩
    have got := readRoot_iff.mpr ⟨r,src,first,rfl,rfl⟩
    rw [load,got]
    exact (loop_iff first.fits (Nat.lt_succ_self _)).mpr trace

theorem load_none_iff : load obs path = none ↔
    (¬ ∃ r src, First obs path r src) ∨
    ∃ r src, First obs path r src ∧ Trace obs r.dir [(codes r.stem,src)] none := by
  constructor
  · intro no
    by_cases read : ∃ r src, First obs path r src
    · obtain ⟨r,src,first⟩ := read
      rw [load,readRoot_iff.mpr ⟨r,src,first,rfl,rfl⟩] at no
      exact .inr ⟨r,src,first,(loop_iff first.fits (Nat.lt_succ_self _)).mp no⟩
    · exact .inl read
  · rintro (bad | ⟨r,src,first,trace⟩)
    · apply Option.eq_none_iff_forall_ne_some.mpr
      intro files yes
      obtain ⟨r,src,first,_⟩ := load_iff.mp yes
      exact bad ⟨r,src,first⟩
    · rw [load,readRoot_iff.mpr ⟨r,src,first,rfl,rfl⟩]
      exact (loop_iff first.fits (Nat.lt_succ_self _)).mpr trace

/-- Success consists of an unmodified prefix, followed only by observed
sibling records. No tentative record from a failed round can leak out. -/
theorem Trace.result (h : Trace obs dir fs out) (eq : out = some files) :
    (∃ imp root, Resolved true files imp root) ∧
    ∃ more, files = fs ++ more ∧ ∀ f ∈ more, Allowed obs dir f := by
  induction h with
  | done done =>
    cases eq
    exact ⟨⟨_,_,done⟩,[],(List.append_nil _).symm,by simp⟩
  | reject => contradiction
  | retry batch _ ih =>
    obtain ⟨resolved,tail,rfl,allowed⟩ := ih eq
    exact ⟨resolved,_,List.append_assoc ..,List.forall_mem_append.mpr ⟨batch.allowed,allowed⟩⟩

theorem load_resolve (h : load obs path = some files) :
    ∃ imp root, resolve true files = some (imp,root) := by
  obtain ⟨_,_,_,trace⟩ := load_iff.mp h
  obtain ⟨imp,root,done⟩ := (trace.result rfl).1
  exact ⟨imp,root,resolve_iff.mpr done⟩

theorem load_observed (h : load obs path = some files) :
    ∃ r src more, First obs path r src ∧ files = (codes r.stem,src) :: more ∧
      (∀ f ∈ more, Allowed obs r.dir f) ∧ Snapshot true files := by
  obtain ⟨r,src,first,trace⟩ := load_iff.mp h
  obtain ⟨⟨_,_,done⟩,more,eq,allowed⟩ := trace.result rfl
  exact ⟨r,src,more,first,eq,allowed,done.snapshot⟩

/-- Optional external-world interpretation. Lookup uses *exact raw path
bytes*. Only matching opened entries must correspond to this stable world.
There is no requirement to open every entry or that every read succeeds. -/
def Stable (obs : Observations) (world : Path → Option Artifact.Bytes) : Prop :=
  ∀ p o, obs p = some o → o.descriptor = o.entry → world p = some o.contents

theorem load_directory {world} (stable : Stable obs world) (h : load obs path = some files) :
    ∃ r src more, Root.Valid path r ∧ files = (codes r.stem,src) :: more ∧
      ∀ f ∈ files, (world (sibling r.dir f.1)).map codes = some f.2 := by
  obtain ⟨r,src,more,first,eq,allowed,_⟩ := load_observed h
  refine ⟨r,src,more,first.valid,eq,?_⟩
  intro f hf
  have read : Observed obs (sibling r.dir f.1) f.2 := by
    rw [eq] at hf
    rcases List.mem_cons.mp hf with rfl | tail
    · rw [first.valid.path_eq]; exact first.observed
    · exact (allowed f tail).observed
  obtain ⟨o,got,ok⟩ := read
  rw [stable _ _ got ok.same,ok.bytes]; rfl

/-- Projecting the descriptor contents in the recorded stem order recovers
the exact list, without any external filesystem hypothesis or second read. -/
theorem load_reconstruct (h : load obs path = some files) :
    ∃ r, Root.Valid path r ∧ (stems files).mapM (fun n =>
      (obs (sibling r.dir n)).map (fun o => (n,codes o.contents))) = some files := by
  have stable : Stable obs (fun p => (obs p).map HostFile.Read.contents) := by
    intro p o found _
    simp only [found,Option.map_some]
  obtain ⟨r,src,more,valid,eq,reads⟩ := load_directory stable h
  refine ⟨r,valid,?_⟩
  clear h eq
  induction files with
  | nil => rfl
  | cons f fs ih =>
    obtain ⟨head,tail⟩ := List.forall_mem_cons.mp reads
    have rest := ih tail
    cases found : obs (sibling r.dir f.1) with
    | none => simp [found] at head
    | some o =>
      simp only [found,Option.map_some,Option.some.injEq] at head
      rw [show stems (f :: fs) = f.1 :: stems fs by rfl,List.mapM_cons,found]
      simp [rest,head]

end FormLang.Stage2.ProofInbox
