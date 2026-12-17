import FormLang.Stage2.ModuleGuestDecideFinish
import FormLang.Stage2.ModuleGuest

/-!
# Total decision by the shipped module splitter on resolved inputs

From either resolver arm (including raw Sys) and just the large input
mailbox, construct a run all the way through slot 16. The status agrees
with the independent source planner in both directions. No termination,
zero scratch, result, replay budget or additional safety premise is used.
This theorem is about the resolver's output domain, not arbitrary pairs of
NUL-delimited byte strings. In particular rejoining the two term sections
needs space for one LF that the resolver proof reserves.
-/
namespace FormLang.Stage2.ModuleGuest
open ProofJobs ProofSource
open ProofImports (File)
open LinuxExec (Entry State Window view)
open LinuxSeed (verify)
open Decision (Failed)

variable {s t : St} {files : List File} {imp root : Cells} {p : Plan}
  {bs : Artifact.Bytes} {w : Window} {x y : State}

theorem Decision.choose (res : ProofImports.Resolved true files imp root) (input : Input imp root s) :
    Failed s ∨ ∃ p, Planned true imp root p := by
  by_cases span : spanOK true imp root = true
  · obtain ⟨u,a⟩ := Span.ready input span
    rcases Root.decideProgram a.toRootInput span with bad | ⟨prog,_,head⟩
    · exact .inl (failed a.run ⟨a.status,a.length⟩ bad)
    exact both input res span (enter a prog head res.root_bound)
  obtain ⟨t,h⟩ := Span.reject input res.bounds.2.1.no_nul res.bounds.2.2.no_nul span
  exact .inl ⟨t,h.run,by rw [h.status]; decide,by rw [h.status]; decide,h.size⟩

/-- Exhaustive also on source-planning failure. The old diagnostic
families additionally determine the exact code and declaration count. -/
theorem failed_iff (res : ProofImports.Resolved true files imp root) (input : Input imp root s) :
    ProofGate.plan true files = none ↔ Failed s := by
  constructor
  · intro denied
    rcases Decision.choose res input with bad | ⟨p,ok⟩
    · exact bad
    cases denied.symm.trans (ProofGate.plan_iff.mpr (ProofGate.From.intro res ok))
  rintro ⟨_,path,positive,_⟩
  rw [ProofGate.plan,ProofImports.resolve_iff.mpr res]
  change build true imp root = none
  cases found : build true imp root with
  | none => rfl
  | some p =>
    have zero := (path.result (build_iff.mp found) input).status
    omega

structure Split (files : List File) (s t : St) : Prop where
  run : Run B.entry s B.halt t
  accept : ∀ p, ProofGate.plan true files = some p → Result p s t
  refuse : ProofGate.plan true files = none ↔ 1 ≤ t.mem 524286 ∧ t.mem 524286 ≤ 5 ∧ t.mem 524287 = 0

theorem split_total (res : ProofImports.Resolved true files imp root) (input : Input imp root s) :
    ∃ t, Split files s t := by
  have existsRun : ∃ t, Run B.entry s B.halt t := by
    rcases Decision.choose res input with ⟨t,path,_⟩ | ⟨p,ok⟩
    · exact ⟨t,path⟩
    obtain ⟨_,path,_⟩ := run ok input
    exact ⟨_,path⟩
  obtain ⟨t,path⟩ := existsRun
  refine ⟨t,path,?_,?_⟩
  · intro p plan
    rw [ProofGate.plan,ProofImports.resolve_iff.mpr res] at plan
    exact path.result (build_iff.mp plan) input
  rw [failed_iff res input]
  constructor
  · rintro ⟨u,other,h⟩
    exact path.unique other ▸ h
  exact fun h => ⟨t,path,h⟩

/-- The same unique fetched run witnesses either all successful output
fields or a nonzero diagnostic, including the guest size reset. -/
structure NativeSplit (bs : Artifact.Bytes) (w : Window) (files : List File) (x y : State) : Prop where
  fetched : ∃ t, Invocation bs w x y t ∧ Split files (named w x) t
  accept : ∀ p, ProofGate.plan true files = some p → Native bs w x y p
  refuse : ProofGate.plan true files = none ↔ (view w y).mem 524286 ≠ 0
  error : (view w y).mem 524286 ≠ 0 →
    1 ≤ (view w y).mem 524286 ∧ (view w y).mem 524286 ≤ 5 ∧ (view w y).mem 524287 = 0

theorem verified_split (ok : verify bs = true) (entry : Entry w x)
    (res : ProofImports.Resolved true files imp root) (input : Input imp root (named w x)) :
    ∃ y, NativeSplit bs w files x y := by
  obtain ⟨t,a⟩ := split_total res input
  obtain ⟨y,call⟩ := verified_run ok entry (Safety.safe_of_entry ok entry) a.run
  have iff : ProofGate.plan true files = none ↔ t.mem 524286 ≠ 0 := by
    refine ⟨fun none => Nat.ne_of_gt (a.refuse.mp none).1,fun nz => ?_⟩
    cases plan : ProofGate.plan true files with
    | none => rfl
    | some p => exact False.elim (nz (a.accept p plan).status)
  exact ⟨y,⟨t,call,a⟩,(fun p plan => call.native (a.accept p plan)),
    by rw [call.ram _ (by decide),iff],by
      rw [call.ram 524286 (by decide),call.ram 524287 (by decide)]
      exact fun nz => a.refuse.mp (iff.mpr nz)⟩

end FormLang.Stage2.ModuleGuest
