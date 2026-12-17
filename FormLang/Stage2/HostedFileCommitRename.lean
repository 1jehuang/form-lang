import FormLang.Stage2.HostedFileCommitSpec

/-! The one rename site in `files.form`, including the two distinct Linux
syscalls and the lack of any fallback from `RENAME_NOREPLACE`. Labels and
syscall arguments below refer to the original named program and registers. -/
namespace FormLang.Stage2.HostedFile.Commit
open HostPort Clean

theorem cleanup_run (s : St) (c : CleanReplies) (h : Ready s) :
    Done B.cleanup s (cleanup (info s) c) (report s.mem) := by
  have run := Clean.cleanup s c h.nofollow
  rw [known,h.saved,ite_eq_right (by decide : (1 : Nat) ≠ 0)] at run
  exact run

theorem release_run (s : St) (c : CleanReplies) :
    Done B.close_parent s (releaseOps (info s).parent c) (report s.mem) := release s c

theorem success_run (s : St) (c : CleanReplies) (writing : 2 < s.regs R.mode) :
    Done B.success s (releaseOps (info s).parent c) ⟨1,s.regs R.size,0,s.mem 50008⟩ := by
  let t := store (store (store s 50006 (s.regs R.size)) 50007 0) 50005 1
  have start : Run B.success s B.close_parent t [] :=
    .slot (.slot (.slot (.no (decide_eq_false (Nat.not_le.mpr writing)) (.jump .refl))))
  refine (release t c).silent start ?_
  intro i off
  have away : ∀ k, 50005 ≤ k → k ≤ 50008 → i ≠ k := by have := off.2.1; omega
  simp [t,store,Isa.upd,away]

private def select (s : St) : St :=
  let base := store (store s 50007 11) 9980 264
  if s.regs R.mode = 5 then store (store base 9980 316) 9985 1 else base

private def renameArgs (s : St) : St :=
  store (store (store (store s 9981 (s.regs R.parent)) 9982 268859456)
    9983 (s.regs R.parent)) 9984 268851456

private def args (s : St) := renameArgs (select s)

private theorem select_run (s : St) : Run B.rename s B.commit (select s) [] := by
  simp only [select]
  split
  · rename_i five
    exact .slot (.slot (.no (decide_eq_false (fun ne => ne five)) (.slot (.slot (.label .refl)))))
  · rename_i notFive
    exact .slot (.slot (.yes (decide_eq_true notFive) .refl))

private theorem commit_run (s : St) (r : Reply) :
    Run B.commit s (if r.rc = 0 then B.success else B.cleanup)
      (reply (renameArgs s) r) [sys (renameArgs s) r] := by
  refine .slot (.slot (.slot (.slot (.sys _ ?_))))
  split
  · rename_i ok
    exact .no' (decide_eq_false (fun ne => ne ok)) ⟨⟨trivial,of_decide_eq_true rfl⟩,trivial⟩ (.label .refl)
  · rename_i fail
    exact .yes' (decide_eq_true fail) ⟨⟨trivial,of_decide_eq_true rfl⟩,trivial⟩ .refl

private theorem dry (s : St) : Plain (args s) := by
  simp only [args,select]
  split <;> exact of_decide_eq_true rfl

private theorem args_frame (s : St) (r : Reply) : Frame s (reply (args s) r) [sys (args s) r] := by
  apply plain_frame _ _ (dry s)
  intro i off
  have slots : ∀ k, 9980 ≤ k → k ≤ 9999 → i ≠ k := by have := off.1; omega
  have diag : i ≠ 50007 := by have := off.2.1; omega
  simp only [args,select]
  split <;> simp [renameArgs,store,Isa.upd,slots,diag]

private theorem args_regs (s : St) (r : Reply) : (reply (args s) r).regs = s.regs := by
  simp only [args,select]; split <;> rfl

private theorem args_report (s : St) (r : Reply) :
    report (reply (args s) r).mem = {report s.mem with error := 11} := by
  rw [plain_report _ _ (dry s)]
  simp only [args,select]; split <;> rfl

private theorem rename_call (s : St) (h : Ready s) :
    call (args s).mem = LinuxMetadata.call (args s).mem
      (.rename (info s).parent (writeMode (info s).mode)) := by
  have modes : s.regs R.mode = 3 ∨ s.regs R.mode = 4 ∨ s.regs R.mode = 5 := by
    have := h.writing; have := h.mode; omega
  rcases modes with m | m | m <;> simp only [info,args,select,m] <;> rfl

/-- Release on success and identity-checked cleanup on failure. No close
of the stage occurs here: it has already been consumed by the caller. -/
theorem rename_run (s : St) (o : CommitReplies) (c : CleanReplies) (h : Ready s) :
    Done B.rename s (renameOps (info s) o c) (renameReport (info s) o (report s.mem)) := by
  have front := (select_run s).trans (commit_run (select s) o.rename)
  have record : Records [sys (args s) o.rename]
      [.meta (.rename (info s).parent (writeMode (info s).mode)) o.rename] :=
    .single (.meta _ _ _ (rename_call s h))
  have frame := args_frame s o.rename
  have regs := args_regs s o.rename
  have pass := h.of_regs regs
  have rep := args_report s o.rename
  rw [renameOps,renameReport]
  by_cases rc : o.rename.rc = 0
  · rw [ite_eq_left rc] at front
    simp only [ite_eq_left rc]
    have tail := success_run _ c pass.writing
    have sameFlag := congrArg Report.missing rep
    change (reply (args s) o.rename).mem 50008 = s.mem 50008 at sameFlag
    rw [info_eq regs,regs,sameFlag] at tail
    exact tail.prepend front record frame
  · rw [ite_eq_right rc] at front
    simp only [ite_eq_right rc]
    have tail := cleanup_run _ c pass
    rw [info_eq regs,rep] at tail
    exact tail.prepend front record frame

end FormLang.Stage2.HostedFile.Commit
