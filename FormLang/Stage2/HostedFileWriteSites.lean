import FormLang.Stage2.HostedFileWriteOpen

/-!
# Private buffers at the issued syscall events

A later store to a correct location cannot repair an earlier wrong argument.
The parent, basename and payload are therefore framed from before `directory`.
The sibling need not be present that early: derive it for `create` and each
subsequent syscall that actually uses its pointer, including cleanup.
-/
namespace FormLang.Stage2.HostedFile.Write
open HostPort
open Artifact (Bytes)
open HostPath (Parts)

private def Early : Action → Prop
  | .meta .directory _ | .meta .random _ | .meta (.target _) _
  | .meta (.descriptor _) _ | .meta (.create _) _ | .meta (.release _) _
  | .pack .. | .unpack .. => True
  | _ => False

private theorem early_ops (mode : Nat) (a : Parts) (o : OpenReplies) :
    ∀ op ∈ openActions mode a o, Early op := by
  rw [openActions,List.forall_mem_append]
  constructor
  · simp only [Open.checkActions,List.forall_mem_cons]
    refine ⟨trivial,?_⟩
    split
    · simp
    rw [statActions,List.forall_mem_cons]; refine ⟨trivial,?_⟩
    split <;> simp [Early]
  split
  · rw [List.forall_mem_append]
    constructor
    · simp only [nameActions,List.forall_mem_cons]
      refine ⟨trivial,?_⟩
      split <;> simp [Early]
    split
    · simp
    rw [Open.createActions,List.forall_mem_cons]; refine ⟨trivial,?_⟩
    split
    · simp
    rw [statActions,List.forall_mem_cons]; refine ⟨trivial,?_⟩
    split <;> simp [Early]
  · simp

private theorem earlier {op : Action} {e : Event} (early : Early op) (rec : Recorded e op)
    (cmd : e.command = 4) (useName : UsesStage e) : Open.StageSite e := by
  cases rec with
  | io => contradiction
  | pack => exact False.elim ((show (5 : Nat) ≠ 4 by decide) cmd)
  | unpack => exact False.elim ((show (6 : Nat) ≠ 4 by decide) cmd)
  | «meta» s r site args =>
    have nr : (sys s r).before 9980 = (LinuxMetadata.call s.mem site).number :=
      congrArg LinuxPort.Call.number args
    have ptr : (sys s r).before 9982 = (LinuxMetadata.call s.mem site).arg2 :=
      congrArg LinuxPort.Call.arg2 args
    cases site <;> try contradiction
    · exact .inl ⟨nr,useName.1⟩
    · have n : (sys s r).before 9980 = 318 := nr
      unfold UsesStage at useName; omega
    · exact .inl ⟨nr,useName.1⟩
    · exact .inr nr
    · exact False.elim ((show 268851456 ≠ 268859456 by decide) (ptr.symm.trans useName.1))
    · have n : (sys s r).before 9980 = 3 := nr
      unfold UsesStage at useName; omega

private theorem after_opened {mode : Nat} {bs : Bytes} {w : WriteReplies} {e : Event}
    {fs : List Event} (records : Records fs (afterOpen mode bs w)) (he : e ∈ fs)
    (useName : UsesStage e) : opened mode w.opening = true := by
  by_cases active : opened mode w.opening = true
  · exact active
  have stop : started mode w.opening ≠ true := fun yes => active (Bool.and_eq_true_iff.mp yes).1
  rw [afterOpen,ite_eq_right stop,ite_eq_right active] at records
  obtain ⟨op,found,rec⟩ := records.action he
  split at found
  · contradiction
  cases List.mem_singleton.mp found
  cases rec with
  | «meta» s _ _ args =>
    have n : (sys s w.clean.release).before 9980 = 3 := congrArg LinuxPort.Call.number args
    unfold UsesStage at useName; omega

private abbrev Stable (i : Nat) : Prop :=
  Caller i ∨ (51000 ≤ i ∧ i < 53000) ∨ (10000000 ≤ i ∧ i < 12000000)

variable {s u t : St} {m : Mem} {a : Parts} {bs : Bytes} {w : WriteReplies} {es fs : List Event}

private theorem stable (post : Open.Post s w.opening u es) (kept : ∀ i, Late i → Keeps u t fs i)
    (i : Nat) (ok : Stable i) : Keeps s t (es ++ fs) i := by
  have atEnd : Late i := by
    rcases ok with cl | h | h
    · exact .inl cl
    · exact .inr (.inl (by omega))
    · exact .inr (.inr h)
  refine Keeps.trans (post.keeps ?_ ?_ ?_) (kept _ atEnd)
  all_goals rcases ok with cl | h | h <;> try omega
  all_goals obtain ⟨_,_,_,_,_⟩ := cl; omega

namespace Entry
variable (h : Entry m a bs s)
include h

private theorem at_stage (post : Open.Post s w.opening u es)
    (rec : Records es (openActions (m 50000) a w.opening))
    (tail : Records fs (afterOpen (m 50000) bs w)) (kept : ∀ i, Late i → Keeps u t fs i)
    (e : Event) (he : e ∈ es ++ fs) (cmd : e.command = 4) (useName : UsesStage e) :
    StageBytes a w.opening e.before := by
  rcases List.mem_append.mp he with before | after
  · obtain ⟨op,found,ok⟩ := rec.action before
    have site := earlier (early_ops _ _ _ _ found) ok cmd useName
    have bytesAt := post.stage_before e before cmd site
    rw [Open.StageBytes,h.stage_eq] at bytesAt
    exact bytesAt
  · have made := (h.opened_iff _).mp (after_opened tail after useName)
    have stored := post.stage_mem made.1
    rw [Open.StageBytes,h.stage_eq] at stored
    have len : (stage a w.opening).length ≤ 42 := by
      rw [stage,(HostPath.stageName_safe _ (bytes_length ..)).1]; split <;> decide
    refine (bytes_eq ?_).trans stored
    intro i hi
    exact (kept _ (.inr (.inl (by omega)))).before _ after

private theorem at_paths {e : Event} (he : e ∈ es)
    (frame : ∀ i, Stable i → Keeps s t es i) : Paths m a e := by
  have valid := (HostPath.prepare_exact.mp h.prep).path
  rw [Paths,ite_eq_right (Nat.not_le.mpr (prepared h.prep).2.1)]
  have bound : a.parent.length ≤ 4096 := by
    have len := valid.window.2.1
    simp only [HostPath.Parts.raw,List.length_append] at len
    rw [HostPath.Parts.parent]; split
    · decide
    · omega
  constructor
  · refine (bytes_eq ?_).trans h.parent
    intro i hi; exact (frame _ (.inr (.inl (by omega)))).before _ he
  · have name := valid.legal.2.1
    refine (bytes_eq ?_).trans h.base
    intro i hi; exact (frame _ (.inr (.inl (by omega)))).before _ he

private theorem at_payload {e : Event} (he : e ∈ es)
    (frame : ∀ i, Stable i → Keeps s t es i) : bytes e.before 10000000 bs.length = bs := by
  have adm := HostPath.prepare_exact.mp h.prep
  have cap := adm.header.2.2.1
  have size := adm.length
  refine (bytes_eq ?_).trans h.payload
  intro i hi
  exact (frame _ (.inr (.inr (by omega)))).before _ he

theorem directory (w : WriteReplies) :
    ∃ t es, Run B.directory s B.halt t es ∧ Records es (directoryActions (m 50000) a bs w) ∧
      report t.mem = result (m 50000) bs w ∧ (∀ i, Caller i → Keeps s t es i) ∧
      ∀ e ∈ es, e.command = 4 → Paths m a e ∧ Contents a bs w e := by
  obtain ⟨u,es,head,rec,post⟩ := Open.run s w.opening h.writing h.upper h.cwd h.lo h.hi
  obtain ⟨t,fs,tail,record,status,kept,readback⟩ := h.continuation post
  rw [h.open_actions] at rec
  have frame := stable post kept
  refine ⟨_,_,head.trans tail,rec.append record,status,fun i off => frame _ (.inl off),?_⟩
  intro e he cmd
  refine ⟨h.at_paths he frame,h.at_payload he frame,h.at_stage post rec record kept _ he cmd,?_⟩
  intro nr
  have window := post.keeps (i := 12000000 + bs.length/8) (by omega) (by omega) (by omega)
  rcases List.mem_append.mp he with before | after
  · exact (window.before e before).trans h.cleared
  · exact (readback _ e after cmd nr).trans (window.frame.trans h.cleared)

end Entry
end FormLang.Stage2.HostedFile.Write
