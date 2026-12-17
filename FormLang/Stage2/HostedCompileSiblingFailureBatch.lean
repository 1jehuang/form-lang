import FormLang.Stage2.HostedCompileBatch
import FormLang.Stage2.HostedCompileSiblingFailureRead

/-! A raw failed batch only witnesses the prefix that actually succeeded.
`later` contributes to the wire size, but no filesystem assumption is
made about these names. The model and the real compiler both stop at the
same field. -/
namespace FormLang.Stage2.HostedCompile.Resolve
open ProofInbox (Directory Root Fits guards cursor sibling data limit observations wire readNext
  ReadRounds ReadCall)
open ProofInbox.Metadata (Inputs)
open ProofImports (File stems)
open ProofJobs (Cells)
open ProofGate.Ingress (Page)
open HostedFile (WriteReplies)
open Artifact (Bytes)

variable {seed : Bytes} {e : Inputs} {world : Directory} {r : Root} {s : St}
  {files before prior todo more : List File} {name unused : Cells} {later : List Cells}

/-- Width is not a caller assumption. A real slot 9 entry supplies the
stronger batch bound even though its general reply bound is 786434. -/
theorem batchWireWidth {names : List Cells}
    (asked : ProofImports.run true files = .error (.batch names)) :
    (wire names).length ≤ 786432 := by
  have snap := (ProofImports.run_batch asked).1
  obtain ⟨_,_,reply⟩ := ImportsGuest.execute snap (fresh snap)
  rw [asked] at reply
  exact reply.batchBound rfl

structure FailedSibling (e : Inputs) (r : Root) (files before : List File)
    (name : Cells) (later : List Cells) : Prop where
  asked : ProofImports.run true files = .error (.batch (stems before ++ name :: later))
  prefixRead : (stems before).foldlM (readNext (observations e.env) r.dir) (cursor files) =
    some (cursor (files ++ before))
  guard : guards r.dir (cursor (files ++ before)) name = true
  failed : ProofInbox.source (observations e.env) (sibling r.dir name)
    (data (cursor (files ++ before)) name) (limit (cursor (files ++ before)) name) = none

namespace FailedSibling

private theorem fits (rounds : ReadRounds (observations e.env) e.path r files) : Fits files := by
  cases rounds with
  | first first => exact first.fits
  | retry _ batch => exact batch.fits

/-- Recover the files of the successful prefix, without presupposing
the wire bound needed by `ReadCall.next`. -/
theorem of_prefix {earlier : List Cells} {atRead : ProofInbox.Cursor}
    (rounds : ReadRounds (observations e.env) e.path r files)
    (asked : ProofImports.run true files = .error (.batch (earlier ++ name :: later)))
    (prefixRead : earlier.foldlM (readNext (observations e.env) r.dir) (cursor files) = some atRead)
    (guard : guards r.dir atRead name = true)
    (failed : ProofInbox.source (observations e.env) (sibling r.dir name)
      (data atRead name) (limit atRead name) = none) :
    ∃ before, stems before = earlier ∧ atRead = cursor (files ++ before) ∧
      FailedSibling e r files before name later := by
  obtain ⟨before,rfl,_,_,rfl⟩ := (ProofInbox.fill_iff (fits rounds)).mp prefixRead
  exact ⟨before,rfl,rfl,asked,prefixRead,guard,failed⟩

/-- A failed reached non-root read determines all the raw inputs of the
failure path, including its exact destination and cursor-dependent limit. -/
theorem of_call {q : ProofInbox.Path} {d n : Nat}
    (call : ReadCall (observations e.env) e.path q d n) (nonroot : d ≠ 3500000)
    (failed : ProofInbox.source (observations e.env) q d n = none) :
    ∃ r files before name later, ReadRounds (observations e.env) e.path r files ∧
      FailedSibling e r files before name later ∧ q = sibling r.dir name ∧
      d = data (cursor (files ++ before)) name ∧ n = limit (cursor (files ++ before)) name := by
  cases call with
  | root => exact (nonroot rfl).elim
  | next rounds asked _ prefixRead guard =>
    obtain ⟨before,_,rfl,bad⟩ := of_prefix rounds asked prefixRead guard failed
    exact ⟨_,_,before,_,_,rounds,bad,rfl,rfl,rfl⟩

variable (bad : FailedSibling e r files before name later)
include bad

theorem width : (wire (stems before ++ name :: later)).length ≤ 786432 :=
  batchWireWidth bad.asked

/-- Independent of a seed, a mount, or any caller memory. -/
theorem step_none : ProofInbox.step (observations e.env) r.dir (cursor files) = none := by
  obtain ⟨published,pos,splitWire,_⟩ := ProofInbox.request_frame bad.asked
  have width := bad.width
  have miss : readNext (observations e.env) r.dir (cursor (files ++ before)) name = none := by
    simp [readNext,bad.guard,bad.failed]
  have stopped : ProofInbox.requests (observations e.env) r.dir (cursor files)
      (wire (stems before ++ name :: later)) = none := by
    simp only [ProofInbox.requests,splitWire,List.reverse_append,List.reverse_singleton,
      List.singleton_append,List.reverse_reverse]
    rw [ite_eq_right (by omega),List.foldlM_append,bad.prefixRead,Option.bind_eq_bind,
      Option.bind_some,List.foldlM_cons,miss]; rfl
  rw [ProofInbox.step]
  split
  · rfl
  · change ProofImports.publish (ProofImports.run true (cursor files).files) = _ at published
    rw [published]; exact congrArg (Option.map ProofInbox.Action.retry) stopped

variable (rounds : ReadRounds (observations e.env) e.path r files)
include rounds

private theorem acquired : (∀ f ∈ before, ProofInbox.Allowed (observations e.env) r.dir f) ∧
    Fits (files ++ before) := by
  obtain ⟨actual,_,all,fit,eq⟩ := (ProofInbox.fill_iff (fits rounds)).mp bad.prefixRead
  have same : before = actual := List.append_cancel_left (congrArg ProofInbox.Cursor.files eq)
  exact same.symm ▸ And.intro all fit

theorem site : FailedSite e r (files ++ before) name :=
  ⟨(bad.acquired rounds).2,bad.guard,.next rounds bad.asked bad.width bad.prefixRead bad.guard,
    bad.failed⟩

/-- Any strictly earlier position has an ordinary `Site`. No successful
`Batch` witness exists for the full request. -/
theorem earlier {a src : Cells} (split : before = prior ++ (a,src) :: todo) :
    Site e r (files ++ prior) a src := by
  obtain ⟨all,full⟩ := bad.acquired rounds
  rw [split] at all full
  have fit : Fits (files ++ prior ++ [(a,src)]) := by
    apply Fits.prefix (more := todo)
    simpa only [List.append_assoc,List.singleton_append] using full
  have prefixRead : (stems prior).foldlM (readNext (observations e.env) r.dir) (cursor files) =
      some (cursor (files ++ prior)) :=
    (ProofInbox.fill_iff (fits rounds)).mpr ⟨prior,rfl,
      fun f hit => all f (List.mem_append_left _ hit),fit.prefix,rfl⟩
  have ok := all (a,src) (List.mem_append_right _ (.head _))
  have next := (ProofInbox.readNext_iff fit.prefix).mpr ⟨src,ok,fit,rfl⟩
  have guard : guards r.dir (cursor (files ++ prior)) a = true := by
    cases check : guards r.dir (cursor (files ++ prior)) a with
    | true => rfl
    | false => simp [readNext,check] at next
  have ask := bad.asked
  have width := bad.width
  simp only [split,stems,List.map_append,List.map_cons,List.append_assoc,List.cons_append]
    at ask width
  have call := ReadCall.next rounds ask width prefixRead guard
  obtain ⟨lo,hi,space,cap⟩ := call.bounds
  refine ⟨fit.prefix,guard,call,(ProofInbox.source_iff lo hi space cap).mpr ⟨ok.observed,?_⟩⟩
  obtain ⟨left,room⟩ := fit.prefix.push_iff.mp fit
  have size := ok.size
  dsimp only at left room size
  unfold limit; omega

/-- The remaining successful reads, then exactly one failed event. All
bodies on and after the failed field are arbitrary queue indices. -/
theorem stop (page : Page) (wr : WriteReplies) (mount : Mounted e world)
    (split : before = prior ++ todo)
    (h : Queue s e.path r (files ++ prior) (todo ++ (name,unused) :: more)) :
    ∃ t es ev, Run B.request s B.halt t (es ++ [ev]) ∧
      Schedule seed e world (filesAt r.dir todo) es ∧
      SiblingHalt e world (sibling r.dir name) s t ev ∧
      es.map HostPort.Event.command = List.replicate todo.length 20 := by
  induction todo generalizing prior s with
  | nil =>
    rw [List.append_nil] at split
    subst prior
    obtain ⟨t,ev,path,halt⟩ := stopRequest page wr mount (bad.site rounds) h
    exact ⟨t,[],ev,path,.nil,halt,rfl⟩
  | cons f rest ih =>
    obtain ⟨a,src⟩ := f
    obtain ⟨u,ev,path,read,next,args⟩ := advance (more := rest ++ (name,unused) :: more)
      page wr mount (bad.earlier rounds split) h
    have resumeAt : resume (rest ++ (name,unused) :: more) = B.request := by cases rest <;> rfl
    rw [resumeAt] at path
    rw [List.append_assoc] at next
    obtain ⟨t,es,last,tail,calls,halt,commands⟩ := ih (prior := prior ++ [(a,src)])
      (by rw [List.append_assoc,List.singleton_append,← split]) next
    refine ⟨t,ev::es,last,path.trans tail,.file read calls,halt.prepend args,?_⟩
    rw [List.map_cons,read.command,commands,List.length_cons,List.replicate_succ]

end FailedSibling
end FormLang.Stage2.HostedCompile.Resolve
