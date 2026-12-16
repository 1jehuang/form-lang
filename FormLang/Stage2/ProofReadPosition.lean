import FormLang.Stage2.ProofStable

/-! Locate the source calls in `ProofInbox.load`. Reach a read only after
all earlier rounds and the earlier fields of this round, but *before*
looking up this path or testing its read result. No command execution or
successful future read is a premise of `ReadCall`. -/
namespace FormLang.Stage2.ProofInbox
open Artifact (codes)
open ProofImports ProofJobs

/-- A resolver entry after the root and zero or more whole retry batches. -/
inductive ReadRounds (obs : Observations) (path : Path) (r : Root) : List File → Prop where
  | first {src} : First obs path r src → ReadRounds obs path r [(codes r.stem,src)]
  | retry {fs more} : ReadRounds obs path r fs → Batch obs r.dir fs more →
      ReadRounds obs path r (fs ++ more)

/-- The service call at the root or at one requested field. Even during
a rejected batch, later fields impose no obligations after a failed read. -/
inductive ReadCall (obs : Observations) (path : Path) : Path → Nat → Nat → Prop where
  | root {r} : Root.Valid path r → ReadCall obs path path 3500000 131072
  | next {r fs before name after s} : ReadRounds obs path r fs →
      run true fs = .error (.batch (before ++ name :: after)) →
      (wire (before ++ name :: after)).length ≤ 786432 →
      before.foldlM (readNext obs r.dir) (cursor fs) = some s →
      guards r.dir s name = true →
      ReadCall obs path (sibling r.dir name) (data s name) (limit s name)

/-- The root goes to a fixed buffer, not to the initially empty cursor.
For a sibling `prior` includes all previous files in this batch as well. -/
def readSite (prior : List File) (name : Cells) : Nat × Nat :=
  if prior = [] then (3500000,131072) else (data (cursor prior) name,limit (cursor prior) name)

variable {obs : Observations} {path q dir : Path} {r : Root} {fs files prior later : List File}
  {f : File} {d m : Nat}

private theorem root_unique {s} (a : Root.Valid path r) (b : Root.Valid path s) : r = s :=
  Option.some.inj ((rootName_iff.mpr a).symm.trans (rootName_iff.mpr b))

private theorem ReadRounds.valid (h : ReadRounds obs path r fs) : r.Valid path := by
  induction h with
  | first first => exact first.valid
  | retry _ _ ih => exact ih

private theorem ReadRounds.fits (h : ReadRounds obs path r fs) : Fits fs := by
  cases h with
  | first first => exact first.fits
  | retry _ batch => exact batch.fits

private theorem ReadRounds.nonempty (h : ReadRounds obs path r fs) : fs ≠ [] := by
  cases h with
  | first => simp
  | retry _ batch => simp [batch.fresh.1]

theorem ReadCall.bounds (h : ReadCall obs path q d m) :
    100000 ≤ d ∧ d < 10000000 ∧ d + m ≤ 10000000 ∧ m ≤ 8388608 := by
  cases h with
  | root => decide
  | next rounds _ _ prefixRead guard =>
    obtain ⟨_,_,_,_,rfl⟩ := (fill_iff rounds.fits).mp prefixRead
    have high := (guards_iff.mp guard).2.2.2
    unfold limit
    simp only [data,cursor] at high ⊢
    omega

private theorem Batch.prefix_read {before after : List File}
    (batch : Batch obs dir fs (before ++ f :: after)) :
    (stems before).foldlM (readNext obs dir) (cursor fs) = some (cursor (fs ++ before)) := by
  have fits := batch.fits
  rw [← List.append_assoc] at fits
  exact (fill_iff fits.prefix.prefix).mpr ⟨before,rfl,fun g hg =>
    batch.allowed g (List.mem_append_left _ hg),fits.prefix,rfl⟩

private def Located (obs : Observations) (path : Path) (r : Root) (prior : List File) (f : File) :=
  let site := readSite prior f.1
  ReadCall obs path (sibling r.dir f.1) site.1 site.2 ∧
    Observed obs (sibling r.dir f.1) f.2 ∧ f.2.length ≤ site.2

private theorem batch_position {before after : List File} (rounds : ReadRounds obs path r fs)
    (batch : Batch obs r.dir fs (before ++ f :: after)) : Located obs path r (fs ++ before) f := by
  obtain ⟨_,_,_,_,read,_,size,_⟩ := batch.position
  have guard : guards r.dir (cursor (fs ++ before)) f.1 = true := by
    unfold readNext at read
    split at read <;> simp_all only [reduceCtorEq,Bool.not_eq_true',Bool.not_eq_false]
  have names : stems (before ++ f :: after) = stems before ++ f.1 :: stems after := by simp [stems]
  have asked := batch.requested
  have width := batch.width
  rw [names] at asked width
  rw [Located,readSite,ite_eq_right (by simp [rounds.nonempty])]
  exact ⟨.next rounds asked width batch.prefix_read guard,
    (batch.allowed f (List.mem_append_right _ (.head _))).observed,size⟩

private theorem ReadRounds.position (rounds : ReadRounds obs path r fs)
    (eq : fs = prior ++ f :: later) : Located obs path r prior f := by
  induction rounds generalizing prior later with
  | first first =>
    rcases List.singleton_eq_append_iff.mp eq with ⟨rfl,eq⟩ | ⟨_,eq⟩
    · cases eq
      change ReadCall obs path (sibling r.dir (codes r.stem)) 3500000 131072 ∧ _
      simp only [first.valid.path_eq]
      exact ⟨.root first.valid,first.observed,first.size⟩
    · contradiction
  | @retry fs more rounds batch ih =>
    rcases List.append_eq_append_iff.mp eq with ⟨before,rfl,rfl⟩ | ⟨mid,old,rest⟩
    · exact batch_position rounds batch
    · cases mid with
      | nil =>
        rw [List.append_nil] at old
        subst prior
        rw [List.nil_append] at rest
        subst more
        simpa only [List.append_nil] using batch_position (before := []) rounds batch
      | cons g tail =>
        cases rest
        exact ih old

private theorem Trace.rounds {out} (tr : Trace obs r.dir fs out)
    (start : ReadRounds obs path r fs) (ok : out = some files) : ReadRounds obs path r files := by
  induction tr with
  | done => cases ok; exact start
  | reject => contradiction
  | retry batch _ ih => exact ih (.retry start batch) ok

/-- Derive the exact limit at every list split, rather than imposing a
per-file size premise on the command environment. -/
theorem read_position (ok : load obs path = some files) (valid : Root.Valid path r)
    (eq : files = prior ++ f :: later) :
    let site := readSite prior f.1
    ReadCall obs path (sibling r.dir f.1) site.1 site.2 ∧
      Observed obs (sibling r.dir f.1) f.2 ∧ f.2.length ≤ site.2 := by
  obtain ⟨_,_,first,tr⟩ := load_iff.mp ok
  cases root_unique valid first.valid
  exact (tr.rounds (.first first) rfl).position eq

/-- On a successful load, any completed prefix has the same continuation.
The implementation's deterministic `step` fixes the entire next cursor. -/
private theorem ReadRounds.remaining (rounds : ReadRounds obs path r fs)
    (ok : load obs path = some files) : Trace obs r.dir fs (some files) := by
  induction rounds with
  | first first =>
    obtain ⟨_,_,other,tr⟩ := load_iff.mp ok
    cases root_unique first.valid other.valid
    obtain ⟨_,a,x⟩ := first.observed
    obtain ⟨_,b,y⟩ := other.observed
    cases Option.some.inj (a.symm.trans b)
    cases x.bytes.trans y.bytes.symm
    exact tr
  | retry prev batch ih =>
    cases ih with
    | done done =>
      have asked := batch.requested
      rw [run_iff.mpr done] at asked
      contradiction
    | retry next later =>
      have one := (step_iff prev.fits).mpr (.inr ⟨_,batch,rfl⟩)
      have two := (step_iff prev.fits).mpr (.inr ⟨_,next,rfl⟩)
      have eq := congrArg Cursor.files (Action.retry.inj (Option.some.inj (one.symm.trans two)))
      simp only [cursor] at eq
      rw [eq]; exact later

/-- No other source calls occur. The converse uses the *actual* prefix
fold of a request frame, so the destination and limit are fixed as well. -/
theorem ReadCall.iff_position (ok : load obs path = some files) (valid : Root.Valid path r) :
    ReadCall obs path q d m ↔ ∃ prior f later, files = prior ++ f :: later ∧
      q = sibling r.dir f.1 ∧ (d,m) = readSite prior f.1 := by
  constructor
  · intro call
    cases call with
    | root =>
      obtain ⟨_,src,more,first,eq,_⟩ := load_observed ok
      cases root_unique valid first.valid
      exact ⟨[],(codes r.stem,src),more,eq,valid.path_eq.symm,rfl⟩
    | @next _ fs _ _ _ _ rounds asked _ prefixRead _ =>
      cases root_unique valid rounds.valid
      cases rounds.remaining ok with
      | done done => rw [run_iff.mpr done] at asked; contradiction
      | retry batch tr =>
        have eq := batch.requested
        rw [asked] at eq
        have names := Stop.batch.inj (Except.error.inj eq.symm)
        obtain ⟨before,rest,rfl,rfl,tail⟩ := List.map_eq_append_iff.mp names
        obtain ⟨f,after,rfl,rfl,_⟩ := List.map_eq_cons_iff.mp tail
        cases Option.some.inj (batch.prefix_read.symm.trans prefixRead)
        obtain ⟨_,more,all,_⟩ := tr.result rfl
        refine ⟨fs ++ before,f,after ++ more,?_,rfl,?_⟩
        · rw [all]; simp only [List.append_assoc,List.cons_append]
        · rw [readSite,ite_eq_right (by simp [rounds.nonempty])]
  · rintro ⟨prior,f,later,eq,rfl,site⟩
    have hit := (read_position ok valid eq).1
    rw [←site] at hit
    exact hit

end FormLang.Stage2.ProofInbox
