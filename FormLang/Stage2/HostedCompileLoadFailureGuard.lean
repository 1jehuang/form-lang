import FormLang.Stage2.HostedCompileSiblingFailure

/-! A request can stop before the next sibling read. The wire still names
all remaining fields, but neither their bodies nor the body of the stopped
field are premises. -/
namespace FormLang.Stage2.HostedCompile.Resolve
open ProofInbox (Root Fits ReadRounds ReadCall cursor guards observations readNext wire)
open ProofInbox.Metadata (Inputs)
open ProofImports (File stems)
open ProofJobs (Cells)

variable {e : Inputs} {r : Root} {files before prior todo : List File}
  {name : Cells} {later : List Cells}

theorem roundFits {obs : ProofInbox.Observations} {q : ProofInbox.Path}
    (rounds : ReadRounds obs q r files) : Fits files := by
  cases rounds with
  | first first => exact first.fits
  | retry _ batch => exact batch.fits

structure FailedGuard (e : Inputs) (r : Root) (files before : List File)
    (name : Cells) (later : List Cells) : Prop where
  asked : ProofImports.run true files = .error (.batch (stems before ++ name :: later))
  prefixRead : (stems before).foldlM (readNext (observations e.env) r.dir) (cursor files) =
    some (cursor (files ++ before))
  guard : guards r.dir (cursor (files ++ before)) name = false

namespace FailedGuard
variable (bad : FailedGuard e r files before name later)
include bad

theorem width : (wire (stems before ++ name :: later)).length ≤ 786432 :=
  batchWireWidth bad.asked

theorem step_none : ProofInbox.step (observations e.env) r.dir (cursor files) = none := by
  obtain ⟨published,_,splitWire,_⟩ := ProofInbox.request_frame bad.asked
  have miss : readNext (observations e.env) r.dir (cursor (files ++ before)) name = none := by
    simp [readNext,bad.guard]
  have stopped : (stems before ++ name :: later).foldlM (readNext (observations e.env) r.dir)
      (cursor files) = none := by
    rw [List.foldlM_append,bad.prefixRead,Option.bind_eq_bind,Option.bind_some,
      List.foldlM_cons,miss]; rfl
  rw [ProofInbox.step]
  split
  · rfl
  · change ProofImports.publish (ProofImports.run true (cursor files).files) = _ at published
    rw [published]
    simp only [ProofInbox.requests,splitWire,List.reverse_append,List.reverse_singleton,
      List.singleton_append,List.reverse_reverse,stopped,ite_self,Option.map_none]

variable (rounds : ReadRounds (observations e.env) e.path r files)
include rounds

theorem acquired : (∀ f ∈ before, ProofInbox.Allowed (observations e.env) r.dir f) ∧
    Fits (files ++ before) := by
  obtain ⟨actual,_,all,fit,eq⟩ := (ProofInbox.fill_iff (roundFits rounds)).mp bad.prefixRead
  have same : before = actual := List.append_cancel_left (congrArg ProofInbox.Cursor.files eq)
  exact same.symm ▸ And.intro all fit

/-- Successful fields before the failed guard have ordinary read sites,
even though there is no completed batch. -/
theorem earlier {a src : Cells} (split : before = prior ++ (a,src) :: todo) :
    Site e r (files ++ prior) a src := by
  obtain ⟨all,full⟩ := bad.acquired rounds
  rw [split] at all full
  have fit : Fits (files ++ prior ++ [(a,src)]) := by
    apply Fits.prefix (more := todo)
    simpa only [List.append_assoc,List.singleton_append] using full
  have head : (stems prior).foldlM (readNext (observations e.env) r.dir) (cursor files) =
      some (cursor (files ++ prior)) :=
    (ProofInbox.fill_iff fit.prefix.prefix).mpr ⟨prior,rfl,
      fun f hit => all f (List.mem_append_left _ hit),fit.prefix,rfl⟩
  have ok := all (a,src) (List.mem_append_right _ (.head _))
  have next := (ProofInbox.readNext_iff fit.prefix).mpr ⟨src,ok,fit,rfl⟩
  unfold readNext at next
  split at next <;> try contradiction
  rename_i pass
  have guard : guards r.dir (cursor (files ++ prior)) a = true := by simpa using pass
  obtain ⟨body,got,eq⟩ := Option.bind_eq_some_iff.mp next
  rw [ProofInbox.push_cursor] at eq
  have bodies : [(a,body)] = [(a,src)] :=
    List.append_cancel_left (congrArg ProofInbox.Cursor.files (Option.some.inj eq))
  have ask := bad.asked
  simp only [split,stems,List.map_append,List.map_cons,List.append_assoc,List.cons_append] at ask
  cases bodies
  exact ⟨fit.prefix,guard,.next rounds ask (batchWireWidth ask) head guard,got⟩

end FailedGuard
end FormLang.Stage2.HostedCompile.Resolve
