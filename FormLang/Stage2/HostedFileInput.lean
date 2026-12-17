import FormLang.Stage2.HostedFileResult
import FormLang.Stage2.HostedFileRead

/-! Compose the raw header, pathname and read cuts, including failure of
the first lookup. The last two theorems move the descriptor interpretation
back to the original caller and the actual returned cells. -/
namespace FormLang.Stage2.HostedFile
open HostPort
open HostPath (Parts)

variable {s u t : St} {pre fs es : List Event} {a : Parts} {m : Mem}
  {o : ReadReplies} {w : WriteReplies} {e : Event}

def IsPack : Action → Prop
  | .pack .. => True
  | _ => False

theorem Records.no_sys {ops : List Action} (records : Records es ops)
    (onlyPacks : ∀ op ∈ ops, IsPack op) (he : e ∈ es) : e.command ≠ 4 := by
  obtain ⟨op,inList,rec⟩ := records.action he
  have pack := onlyPacks op inList
  cases rec with
  | «meta» | io | unpack => contradiction
  | pack => exact of_decide_eq_true rfl

theorem Header.only_packs (m : Mem) (a : Parts) : ∀ op ∈ packs m a, IsPack op := by
  unfold packs Path.packs
  split <;> simp [IsPack]

theorem reject (s : St) (rd : ReadReplies) (wr : WriteReplies) (bad : HostPath.request s.mem = none) :
    ∃ t es, Run B.entry s B.halt t es ∧ Post s.mem rd wr t es := by
  obtain ⟨t,steps,fail,frame⟩ := Header.reject s bad
  have zero : t.mem 50005 = 0 := congrArg Report.pass fail
  refine ⟨_,_,steps,?_,?_,by simp,fun i off _ => frame i off,by simp,by simp,?_,?_⟩
  · rw [actions,bad]; exact .nil
  · rw [result,bad]; exact fail
  · simp [bad]
  · simp [zero]

namespace Header.Entry
variable (h : Entry s a u pre)

include h in
theorem count (rd : ReadReplies) : Read.count u rd = Read.count (input s.mem) rd := by
  simp only [Read.count,Read.span,h.data,h.width]; rfl

include h in
theorem read_actions (rd : ReadReplies) : Read.actions u rd = Read.actions (input s.mem) rd := by
  simp only [Read.actions,Read.prefixActions,Read.entryActions,Read.openActions,Read.ok,Read.reached,
    Read.accepted,Read.span,Read.count,h.mode,h.size,h.data,h.width]; rfl

include h in
theorem read_report (rd : ReadReplies) (post : Read.Post u rd t fs) :
    report t.mem = readReport s.mem rd := by
  rw [report,post.pass,post.actual,post.error,post.missing]
  simp only [readReport,Read.error,Read.ok,Read.reached,Read.accepted,Read.span,h.size,h.data,h.width]
  rfl

include h in
theorem read_frame (post : Read.Post u o t fs) (reading : s.mem 50000 ≤ 2) (i : Nat) (off : Caller i)
    (guard : 2 < s.mem 50000 ∨ t.mem 50005 ≠ 1 ∨ i < s.mem 50002 ∨
      s.mem 50002 + Read.count (input s.mem) o ≤ i) : t.mem i = s.mem i := by
  have := off.status; have := off.paths; have := off.buffers
  have prot : Read.Protected i := ⟨off.slots,by omega,by omega,off.stack,by omega,by omega⟩
  apply Eq.trans _ (h.keeps i off).frame
  apply post.unchanged prot (by omega) (by omega)
  rw [h.data,h.count]
  rcases guard.resolve_left (Nat.not_lt.mpr reading) with no | bound
  · exact .inl (Bool.eq_false_iff.mpr (fun hit => no (post.pass_iff.mpr hit)))
  · exact .inr bound

include h in
theorem read_paths (post : Read.Post u o t fs) (reading : s.mem 50000 ≤ 2)
    (he : e ∈ fs) : Paths s.mem a e := by
  rw [Paths,ite_eq_left reading]
  have len := (HostPath.request_exact.mp h.request).2.window.2.1
  refine (bytes_eq ?_).trans (h.packed.input reading)
  intro i small
  exact post.before e he _ (by omega) (by omega)

end Header.Entry

theorem input_run (s : St) (rd : ReadReplies) (wr : WriteReplies)
    (req : HostPath.request s.mem = some a) (reading : s.mem 50000 ≤ 2) :
    ∃ t es, Run B.entry s B.halt t es ∧ Post s.mem rd wr t es := by
  obtain ⟨u,pre,head,packs,h⟩ := Header.accept s a req
  rw [Header.dispatch,ite_eq_left reading] at head
  obtain ⟨lo,_,cap,width⟩ := (HostPath.request_exact.mp req).1
  have zero : u.mem 50005 = 0 ∧ u.mem 50006 = 0 ∧ u.mem 50008 = 0 :=
    ⟨congrArg Report.pass h.status,congrArg Report.actual h.status,congrArg Report.missing h.status⟩
  obtain ⟨t,fs,tail,record,post⟩ := Read.run u rd (h.mode.symm ▸ lo) (h.mode.symm ▸ reading)
    h.cwd (h.size.symm ▸ cap) (h.width.symm ▸ width) zero
  refine ⟨_,_,head.trans tail,?_,?_,?_,h.read_frame post reading,?_,?_,?_,?_⟩
  · simp only [actions,req,ite_eq_left reading,← h.read_actions rd]
    exact packs.append record
  · simp only [result,req,ite_eq_left reading]
    exact h.read_report _ post
  · intro i off e he
    have := off.status; have := off.paths; have := off.buffers
    rcases List.mem_append.mp he with old | next
    · exact (h.keeps i off).before e old
    · exact (post.command ⟨off.slots,by omega,by omega,off.stack,by omega,by omega⟩ e next).trans
        (h.keeps i off).frame
  · intro b lookup e he sys
    cases Option.some.inj (req.symm.trans lookup)
    rcases List.mem_append.mp he with old | next
    · exact False.elim (packs.no_sys (Header.only_packs _ _) old sys)
    · exact h.read_paths post reading next
  · intro _ _ prep; exact False.elim (Nat.not_lt.mpr reading (prepared prep).2.1)
  · intro b lookup _
    cases Option.some.inj (req.symm.trans lookup)
    exact ⟨s,u,pre,fs,rfl,rfl,h,head,tail,post⟩
  · intro _ hit
    have cells := post.cells (post.pass_iff.mp hit)
    rw [h.data,h.width,h.count] at cells
    exact cells

variable {f : HostFile.Read} {err : Option (Fin 4095)}

private theorem observed (h : Header.Entry s a u pre) (rd : ReadReplies) :
    Read.observed u rd = Read.observed (input s.mem) rd ∧ Read.reached u rd = Read.reached (input s.mem) rd := by
  simp only [Read.observed,Read.reached,Read.accepted,Read.span,h.data,h.size,h.width]; exact ⟨rfl,rfl⟩

/-- External metadata and byte-receipt semantics are needed only at the
corresponding reached cuts. The report and transfer still come from `run`. -/
theorem Post.read_refines (post : Post m o w t es) (req : HostPath.request m = some a)
    (reading : m 50000 ≤ 2) (os : Read.OS (input m) o f err) :
    Read.result (input m) t = if Read.observed (input m) o ∧ err = none then
      HostFile.read (m 50002) (m 50003) (m 50004) f else none := by
  obtain ⟨s,u,pre,fs,rfl,_,h,_,_,done⟩ := post.readCut _ req reading
  obtain ⟨seen,got⟩ := observed h o
  have live : Read.OS u o f err := ⟨fun r => os.stat (seen ▸ r),fun r => os.input (got ▸ r)⟩
  have cap := (HostPath.request_exact.mp req).1.2.2.1
  have exactRead := done.refines (h.size.symm ▸ cap) live
  rw [Read.result,h.data,h.size,h.width,seen] at exactRead
  exact exactRead

theorem Post.read_exact (post : Post m o w t es) (reading : m 50000 ≤ 2)
    (os : Read.OS (input m) o f err) (hit : t.mem 50005 = 1) :
    err = none ∧ f.descriptor = f.entry ∧ f.contents.length = f.size ∧ f.size ≤ m 50003 ∧
    f.size ≤ f.limit ∧ f.closed ∧ HostPacking.pack (m 50004)
      (HostPath.cells t.mem (m 50002) (t.mem 50006 / m 50004)) = some f.contents := by
  obtain ⟨a,req,_⟩ := post.read_success reading hit
  have eq := post.read_refines req reading os
  rw [Read.result,ite_eq_left hit] at eq
  split at eq
  · rename_i good; exact ⟨good.2,HostFile.read_exact eq.symm⟩
  · contradiction

end FormLang.Stage2.HostedFile
