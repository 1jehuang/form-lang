import FormLang.Stage2.HostedCompileLoadFailureGuard
import FormLang.Stage2.HostedCompileRoundFailure

/-! Source-level failures of the ordinary import traversal. No execution,
mount, successful future reads or chosen failure position are assumed. -/
namespace FormLang.Stage2.HostedCompile.Resolve
open ProofInbox (Batch ReadRounds Root Trace cursor guards observations readNext)
open ProofInbox.Metadata (Inputs)
open ProofImports (File stems)
open ProofJobs (Cells)

variable {e : Inputs} {r : Root} {files : List File}

/-- Invert the finite fold at the first failure, retaining the exact state
reached by its successful prefix. -/
private theorem firstFailure {α σ : Type} {f : σ → α → Option σ} {s : σ} {xs : List α}
    (failed : xs.foldlM f s = none) :
    ∃ before x later t, xs = before ++ x :: later ∧ before.foldlM f s = some t ∧ f t x = none := by
  induction xs generalizing s with
  | nil => contradiction
  | cons x xs ih =>
    cases head : f s x with
    | none => exact ⟨[],x,xs,s,rfl,rfl,head⟩
    | some u =>
      rw [List.foldlM_cons,head,Option.bind_eq_bind,Option.bind_some] at failed
      obtain ⟨before,y,later,t,rfl,read,miss⟩ := ih failed
      refine ⟨x :: before,y,later,t,rfl,?_,miss⟩
      rw [List.foldlM_cons,head]; exact read

/-- A requested batch cannot fail merely because its wire is too wide.
Inverting the fold recovers the prefix files and the exact stopped name. -/
theorem failedRequest {names : List Cells}
    (rounds : ReadRounds (observations e.env) e.path r files)
    (asked : ProofImports.run true files = .error (.batch names))
    (stuck : ¬ ∃ more, Batch (observations e.env) r.dir files more) :
    ∃ before name later, names = stems before ++ name :: later ∧
      (FailedSibling e r files before name later ∨ FailedGuard e r files before name later) := by
  have fits := roundFits rounds
  have failed : names.foldlM (readNext (observations e.env) r.dir) (cursor files) = none := by
    apply Option.eq_none_iff_forall_ne_some.mpr
    intro t read
    obtain ⟨more,rfl,allowed,fit,_⟩ := (ProofInbox.fill_iff fits).mp read
    exact stuck ⟨more,asked,batchWireWidth asked,allowed,fit⟩
  obtain ⟨earlier,name,later,t,rfl,read,miss⟩ := firstFailure failed
  obtain ⟨before,rfl,_,_,rfl⟩ := (ProofInbox.fill_iff fits).mp read
  refine ⟨before,name,later,rfl,?_⟩
  cases check : guards r.dir (cursor (files ++ before)) name with
  | false => exact .inr ⟨asked,read,check⟩
  | true =>
    refine .inl ⟨asked,read,check,Option.eq_none_iff_forall_ne_some.mpr ?_⟩
    intro body got
    simp [readNext,check,got] at miss

/-- Accumulate only completed retries. The last round has neither a
resolved closure nor a complete next batch. -/
private theorem lastFailedRound {obs : ProofInbox.Observations} {q : ProofInbox.Path}
    {out : Option (List File)} (trace : Trace obs r.dir files out)
    (rounds : ReadRounds obs q r files) (failed : out = none) :
    ∃ current, ReadRounds obs q r current ∧ ProofImports.resolve true current = none ∧
      ¬ ∃ more, Batch obs r.dir current more := by
  induction trace with
  | done => contradiction
  | reject unresolved stuck =>
    exact ⟨_,rounds,ProofImports.resolve_none_iff.mpr unresolved,stuck⟩
  | retry batch _ ih => exact ih (.retry rounds batch) failed

/-- With a valid root path, loading fails exactly at the root read, a
non-request resolver error, a reached sibling read, or the guards before
that read. The observations determine all four cases without a host run. -/
theorem loadFailure_iff (valid : r.Valid e.path) :
    ProofInbox.load (observations e.env) e.path = none ↔
      ProofInbox.source (observations e.env) e.path 3500000 131072 = none ∨
      (∃ files, RoundFailure (observations e.env) e.path r files) ∨
      (∃ files before name later, ReadRounds (observations e.env) e.path r files ∧
        FailedSibling e r files before name later) ∨
      ∃ files before name later, ReadRounds (observations e.env) e.path r files ∧
        FailedGuard e r files before name later := by
  constructor
  · intro failed
    rcases ProofInbox.load_none_iff.mp failed with noFirst | ⟨other,src,first,trace⟩
    · left
      apply Option.eq_none_iff_forall_ne_some.mpr
      intro src got
      obtain ⟨lo,hi,space,cap⟩ := (ProofInbox.ReadCall.root (obs := observations e.env) valid).bounds
      obtain ⟨observed,size⟩ := (ProofInbox.source_iff lo hi space cap).mp got
      exact noFirst ⟨r,src,valid,observed,size⟩
    · have same : r = other := Option.some.inj
        ((ProofInbox.rootName_iff.mpr valid).symm.trans (ProofInbox.rootName_iff.mpr first.valid))
      subst other
      right
      obtain ⟨current,rounds,unresolved,stuck⟩ := lastFailedRound trace (.first first) rfl
      by_cases request : ∃ names, ProofImports.run true current = .error (.batch names)
      · obtain ⟨names,asked⟩ := request
        obtain ⟨before,name,later,_,bad⟩ := failedRequest rounds asked stuck
        rcases bad with sibling | guard
        · exact .inr (.inl ⟨current,before,name,later,rounds,sibling⟩)
        · exact .inr (.inr ⟨current,before,name,later,rounds,guard⟩)
      · exact .inl ⟨current,roundFailure_iff_unresolved.mpr ⟨rounds,unresolved,request⟩⟩
  · rintro (root | ⟨_,bad⟩ | ⟨_,_,_,_,rounds,bad⟩ | ⟨_,_,_,_,rounds,bad⟩)
    · simp [ProofInbox.load,ProofInbox.readRoot,ProofInbox.rootName_iff.mpr valid,root]
    · exact bad.load_none
    · exact load_none_of_step rounds bad.step_none
    · exact load_none_of_step rounds bad.step_none

end FormLang.Stage2.HostedCompile.Resolve
