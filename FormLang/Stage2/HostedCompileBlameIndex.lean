import FormLang.Stage2.HostedCompileBlameTerm
import FormLang.Stage2.ProofDriverNative

/-!
# Error 4 selects a name of the reached job

Slots 13 and 15 report the unique name. For the shared term job we use
both monitored calls: the parser publishes a tape ending in a commit,
and the checker runs on that very tape. The guard counts its commits.
No parser success is assumed for a job that did not reach its checker.
-/
namespace FormLang.Stage2.HostedCompile.Blame
open ProofDriver
open ProofJobs (Job)
open TermSource (Batch Parsed)
open LinuxExec (view)

private theorem last_commit {expand g lines rows ws} (h : Batch expand g lines rows ws)
    (pos : 0 < rows.length) : ∃ pre, ∃ k : TermKernel.Kind, ws = pre ++ [k.opcode,0] := by
  induction h with
  | nil => contradiction
  | @cons _ _ _ row rows code _ _ _ decl rest ih =>
    cases rows with
    | nil =>
      cases rest
      cases decl with
      | @mk a b => exact ⟨a ++ b,row.kind,List.append_nil _⟩
    | cons =>
      obtain ⟨pre,k,suffix⟩ := ih (Nat.succ_pos _)
      exact ⟨code ++ pre,k,by rw [suffix,List.append_assoc]⟩

/-- The count at the base of the restored parser publication is not
merely an upper bound on the checker input. -/
private theorem counted {mode expand text f} {m : RAM} (parsed : Parsed mode expand text f)
    (data : SelfHost.At m 524288 f.words) : TermHeap.words m = f.words := by
  obtain ⟨n,wire,_,size⟩ := parsed.extent
  have header : m 524288 = n := (SelfHost.Stage1.At_cons.mp (wire ▸ data)).1
  apply List.ext_getElem
  · rw [TermHeap.words,List.length_cons,TermHeap.pairs_length,header,← size]
    exact (congrArg List.length wire).symm
  · intro i hi hj
    exact (TermHeap.words_at m i hi).symm.trans (data i hj)

variable {seed : Artifact.Bytes} {h : RAM} {io : Ports} {tr : Trace} {j : Job} {f : Fault}

private theorem term_fault (mon : Monitored seed h io tr) (ok : LinuxSeed.verify seed = true)
    (head : header h = true) (valid : j.valid (large (h 12012)) = true)
    (called : Called h io j) (term : j.kind = 3) (bad : checked h io j 524287 ≠ 1) :
    0 < checked h io j 524286 ∧ checked h io j 524286 ≤ j.names.length := by
  obtain ⟨_,status,guarded⟩ := precheck_iff.mp called.2
  obtain ⟨_,_,_,_,_,_,commits⟩ := (term_guard term).mp guarded
  obtain ⟨source,parsed,publication,_,_⟩ := (mon.terms ok).publication ok head valid called.1 term status
  obtain ⟨pre,k,last⟩ := last_commit parsed.batch parsed.declared.2
  obtain ⟨w,x,start,n,y,initial,same,safe,addr,run,out⟩ := mon.checkers.executed ok j called
  rw [term] at addr
  have data := same.input (Nat.le_trans (frame_room head valid called.2).2.2.2 (by decide))
  rw [publication] at data
  have tape := counted parsed data
  rw [out 524287 (by decide)] at bad
  have hit := term_index ok initial (safe term) addr run (by rw [tape,last] :
    (TermHeap.words (view w x).mem).tail = pre ++ [k.opcode,0]) bad
  rw [tape,← publication,commits] at hit
  rw [out 524286 (by decide)]
  exact hit

private theorem checker_error (failed : attempt h io j = some f) (err : f.error = 4) :
    precheck h io j = 0 ∧ checked h io j 524287 ≠ 1 ∧
      f.index = if j.kind = 3 then checked h io j 524286 else 1 := by
  unfold attempt at failed
  dsimp only at failed
  split at failed
  · cases failed; simp at err
  split at failed
  · cases failed; simp [badFrame] at err
  rename_i guarded
  split at failed
  · rename_i bad
    cases failed
    exact ⟨by omega,bad,rfl⟩
  split at failed <;> cases failed <;> simp [badFrame] at err

/-- One-based blame index on a real reached checker rejection, including
failures of the term checker after an earlier successful commit. -/
theorem index (mon : Monitored seed h io tr) (ok : LinuxSeed.verify seed = true)
    (head : header h = true) (valid : j.valid (large (h 12012)) = true)
    (seen : j ∈ (run h io).seen) (failed : attempt h io j = some f) (err : f.error = 4) :
    0 < f.index ∧ f.index ≤ j.names.length := by
  obtain ⟨pre,bad,eq⟩ := checker_error failed err
  rw [eq]
  split
  · rename_i kind
    exact term_fault mon ok head valid ⟨seen,pre⟩ kind bad
  simp only [Job.valid,Bool.and_eq_true,decide_eq_true_eq] at valid
  exact ⟨Nat.zero_lt_one,List.length_pos_iff.mpr valid.1.1.2.2.1⟩

end FormLang.Stage2.HostedCompile.Blame
