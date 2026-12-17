import FormLang.Stage2.HostedFileWriteFinish
import FormLang.Stage2.HostedFileOpen

/-! Compose `directory` and `stage_name` with all four continuations. The
previous target identity comes from the original regular entry if present,
never from stale dev/ino registers. Failure after exclusive creation but
before saving a descriptor identity has its own close/unlink trace. -/
namespace FormLang.Stage2.HostedFile.Write.Entry
open HostPort
open Artifact (Bytes)
open HostPath (Parts)

variable {s u : St} {es : List Event} {m : Mem} {a : Parts} {bs : Bytes} {w : WriteReplies}
  (h : Entry m a bs s)
include h

theorem writing : 2 < s.regs R.mode := h.mode.symm ▸ (prepared h.prep).2.1

theorem upper : s.regs R.mode ≤ 5 := h.mode.symm ▸ (HostPath.prepare_exact.mp h.prep).header.2.1

theorem named_iff (o : OpenReplies) : named (m 50000) o = true ↔ Open.Naming s o := by
  rw [named,decide_eq_true_eq,Open.Naming,h.mode]

theorem opened_iff (o : OpenReplies) : opened (m 50000) o = true ↔ Open.Opened s o := by
  simp only [opened,Bool.and_eq_true,h.named_iff,decide_eq_true_eq,Open.Opened,Open.Creating,and_assoc]

theorem stage_eq (o : OpenReplies) : Open.stage s o.random = stage a o :=
  Open.stage_eq s o.random a.name h.dot

theorem open_actions (o : OpenReplies) : Open.actions s o = openActions (m 50000) a o := by
  simp only [Open.actions,openActions,h.named_iff,nameActions,Open.nameActions,h.stage_eq,Open.src,h.dot]

private theorem opening_report (post : Open.Post s w.opening u es) :
    report u.mem = .fail (if named (m 50000) w.opening then 7 else 6) := by
  have kept (i) (bound : 50005 ≤ i ∧ i ≤ 50008) (ne : i ≠ 50007) : u.mem i = s.mem i :=
    post.frame (by omega) ne (by omega)
  rw [report,kept 50005 (by decide) (by decide),kept 50006 (by decide) (by decide),post.error,
    kept 50008 (by decide) (by decide)]
  simp only [h.named_iff]
  exact congrArg (fun r : Report => {r with error := if Open.Naming s w.opening then 7 else 6}) h.status

theorem live (post : Open.Post s w.opening u es) (openedOk : Open.Opened s w.opening) :
    Live (m 50000) bs w.opening u := by
  have ok := openedOk.1.1
  have reg (i : Fin 21) (le : i.val ≤ 5) := post.reg i (.inl le)
  have adm := HostPath.prepare_exact.mp h.prep
  have marked := h.opening_report post
  rw [ite_eq_left ((h.named_iff _).mpr ok)] at marked
  refine ⟨adm.write,adm.header.2.1,(reg _ (by decide)).trans h.mode,(reg _ (by decide)).trans h.size,
    ?_,post.parent,post.fd openedOk.1,?_,?_,marked,?_⟩
  · rw [Measured,reg R.data (by decide),reg R.size (by decide),reg R.width (by decide),
      post.reg R.count (.inr (.inl rfl)),post.reg R.last (.inr (.inr rfl))]
    exact h.span
  · rw [Commit.prior,post.prior ok,previous]
    split
    · rename_i old
      rw [ite_eq_right (by decide : (1 : Nat) ≠ 0),post.dev ok old,post.ino ok old]
    · rfl
  · rw [post.stageDev openedOk,post.stageIno openedOk]
  · intro i bound
    exact (post.frame (by omega) (by omega) (by omega)).trans (h.padded i bound)

private theorem opened_target (o : OpenReplies) (yes : opened (m 50000) o = true) :
    Open.target s o = if o.initial.regular then B.stage_fd else B.abort_stage := by
  obtain ⟨⟨⟨dir,prior⟩,full⟩,fd⟩ := (h.opened_iff o).mp yes
  rw [Open.target,ite_eq_right (Nat.not_lt.mpr dir),ite_eq_left prior,
    ite_eq_right (fun ne => ne full),Open.createTarget,ite_eq_right (Nat.not_lt.mpr fd)]

private theorem early_target (o : OpenReplies) (no : opened (m 50000) o ≠ true) :
    Open.target s o = if o.directory.rc > 2147483647 then B.halt else B.close_parent := by
  have failed := mt (h.opened_iff o).mpr no
  rw [Open.target]
  split
  · rfl
  rename_i dir
  split
  · rename_i prior
    split
    · rfl
    rename_i full
    have fd : o.create.rc > 2147483647 := Nat.lt_of_not_ge (fun ok =>
      failed ⟨⟨⟨Nat.le_of_not_lt dir,prior⟩,by omega⟩,ok⟩)
    rw [Open.createTarget,ite_eq_left fd]
  · rfl

theorem continuation (post : Open.Post s w.opening u es) :
    Finished (Open.target s w.opening) u (afterOpen (m 50000) bs w) (result (m 50000) bs w) := by
  by_cases startedOk : started (m 50000) w.opening = true
  · obtain ⟨yes,reg⟩ := Bool.and_eq_true_iff.mp startedOk
    rw [h.opened_target _ yes,ite_eq_left reg]
    exact (h.live post ((h.opened_iff _).mp yes)).run startedOk
  rw [afterOpen,ite_eq_right startedOk,result,ite_eq_right startedOk,←h.opening_report post]
  by_cases yes : opened (m 50000) w.opening = true
  · have initial : w.opening.initial.regular ≠ true := fun reg => startedOk (Bool.and_eq_true_iff.mpr ⟨yes,reg⟩)
    rw [h.opened_target _ yes,ite_eq_right initial,ite_eq_left yes]
    have created := (h.opened_iff _).mp yes
    have mode := post.reg R.mode (.inl (by decide))
    have abort := Clean.abort u w.clean (by have := h.writing; omega)
    rw [post.parent,post.fd created.1,post.reg R.size (.inl (by decide)),h.size,Clean.known,
      post.created created,ite_eq_left rfl] at abort
    exact finished abort
  rw [h.early_target _ yes,ite_eq_right yes]
  split
  · exact finished (.halt u)
  · have release := Clean.release u w.clean
    rw [post.parent] at release
    exact finished release

end FormLang.Stage2.HostedFile.Write.Entry
