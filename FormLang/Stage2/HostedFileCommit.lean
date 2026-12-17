import FormLang.Stage2.HostedFileCommitRename

/-!
# Close and publication rechecks in the checked guest

The two named calls to `newfstatat` are made in order, with the same parent
fd as the later rename. Only a regular *matching* stage reaches the target
lookup. Identity mismatch, stat error and ENOENT take distinct paths.
-/
namespace FormLang.Stage2.HostedFile.Commit
open HostPort Clean

private theorem recheck (s : St) :
    Run B.recheck s (if some (s.mem 54000,s.mem 54001) = prior s then B.rename else B.cleanup) s [] := by
  have front : Run B.recheck s (if s.regs R.prior = 0 then B.cleanup else
      if (s.mem 54000,s.mem 54001) = (s.regs R.dev,s.regs R.ino) then B.rename else B.cleanup) s [] := by
    rw [identity_test]
    exact choose .refl (mismatch (l := .cleanup) (mismatch (l := .cleanup) (.label .refl)))
  by_cases absent : s.regs R.prior = 0 <;> simp only [prior,absent,ite_true,ite_false,
    Option.some.injEq,reduceCtorEq] at front ⊢ <;> exact front

private theorem target_stat (s : St) (r : Reply) (seven : s.regs R.state = 7) :
    Run B.entry_stat s (if agrees (prior s) r then B.rename else B.cleanup)
      (Stat.out .entry s r) (Stat.events .entry s r) := by
  have check := Stat.run .entry s r
  rw [Stat.target_seven s r seven] at check
  by_cases regular : r.regular = true
  · rw [ite_eq_left regular] at check
    have cmp := recheck (Stat.out .entry s r)
    simp only [prior,Stat.dev,Stat.ino,Stat.regs] at cmp
    have eq : agrees (prior s) r = true ↔ some r.fields.id = prior s := by
      unfold Reply.regular at regular
      rw [agrees,decide_eq_true_eq,LinuxMetadata.lookup,ite_eq_left regular,Option.some.injEq]
    simp only [eq]
    exact check.thenSilent cmp
  rw [ite_eq_right regular] at check
  have eq : agrees (prior s) r = true ↔ r.rc = Stat.enoent ∧ s.regs R.prior = 0 := by
    unfold Reply.regular at regular
    rw [agrees,decide_eq_true_eq,LinuxMetadata.lookup,ite_eq_right regular]
    change (if r.rc = Stat.enoent then some none else none) = some (prior s) ↔ _
    by_cases miss : r.rc = Stat.enoent <;> by_cases prev : s.regs R.prior = 0 <;>
      simp [prior,prev,miss]
  simp only [eq]
  exact check

private theorem target_entry (s : St) (o : CommitReplies) (c : CleanReplies) (h : Ready s)
    (seven : s.regs R.state = 7) (name : s.mem 9982 = 268851456) :
    Done B.entry_stat s (targetOps (info s) o c) (targetReport (info s) o (report s.mem)) := by
  have front := target_stat s o.target seven
  have record := Stat.target_records s o.target h.nofollow name
  have frame := stat_frame .entry s o.target
  have rep := stat_report .entry s o.target (by omega)
  have regs := Stat.regs .entry s o.target
  rw [targetOps,targetReport]
  change Run _ _ (if agrees (info s).prior o.target then B.rename else B.cleanup) _ _ at front
  by_cases equal : agrees (info s).prior o.target = true
  · simp only [ite_eq_left equal] at front ⊢
    have tail := rename_run _ o c (h.of_regs regs)
    rw [info_eq regs,rep] at tail
    exact tail.prepend front record frame
  · simp only [ite_eq_right equal] at front ⊢
    have tail := cleanup_run _ c (h.of_regs regs)
    rw [info_eq regs,rep] at tail
    exact tail.prepend front record frame

private theorem target_run (s : St) (o : CommitReplies) (c : CleanReplies) (h : Ready s) :
    Done B.stage_checked s (targetOps (info s) o c) (targetReport (info s) o (report s.mem)) := by
  let u := store (setReg s R.state 7) 9982 268851456
  have front : Run B.stage_checked s B.entry_stat u [] := .assign (.slot (.jump .refl))
  have tail := target_entry u o c ⟨h.writing,h.mode,h.saved⟩ rfl rfl
  refine tail.silent front ?_
  intro i off
  exact ite_eq_right (show i ≠ 9982 by have := off.1; omega)

private theorem sibling_run (s : St) (o : CommitReplies) (c : CleanReplies) (h : Ready s)
    (six : s.regs R.state = 6) :
    Done B.inspect_stage s (siblingOps (info s) o c) (siblingReport (info s) o (report s.mem)) := by
  have front : Run B.inspect_stage s (if same (info s).stage o.sibling then B.stage_checked
      else if o.sibling.regular then B.close_parent else B.cleanup)
      (Stat.out .inspect s o.sibling) (Stat.events .inspect s o.sibling) := by
    have path := inspect s o.sibling (.inl six)
    simp only [six,show (6 : Nat) = 8 ↔ False by decide,or_false,ite_false] at path
    exact path
  have record := Stat.sibling_records s o.sibling h.nofollow
  have frame := stat_frame .inspect s o.sibling
  have rep := stat_report .inspect s o.sibling (by omega)
  have regs := Stat.regs .inspect s o.sibling
  rw [siblingOps,siblingReport]
  by_cases matchId : same (info s).stage o.sibling = true
  · simp only [ite_eq_left matchId] at front ⊢
    have tail := target_run _ o c (h.of_regs regs)
    rw [info_eq regs,rep] at tail
    exact tail.prepend front record frame
  simp only [ite_eq_right matchId] at front ⊢
  by_cases regular : o.sibling.regular = true
  · rw [ite_eq_left regular] at front ⊢
    have tail := release_run (Stat.out .inspect s o.sibling) c
    rw [info_eq regs,rep] at tail
    exact tail.prepend front record frame
  · rw [ite_eq_right regular] at front ⊢
    have tail := cleanup_run _ c (h.of_regs regs)
    rw [info_eq regs,rep] at tail
    exact tail.prepend front record frame

private theorem closed (s : St) (o : CommitReplies) (c : CleanReplies) (h : Ready s)
    (rc : s.mem 9987 = c.close.rc) :
    Done B.stage_closed s (if c.close.rc = 0 then siblingOps (info s) o c else cleanup (info s) c)
      (result (info s) o c (report s.mem)) := by
  rw [result]
  split
  · rename_i ok
    let u := setReg (store s 50007 10) R.state 6
    have front : Run B.stage_closed s B.inspect_stage u [] :=
      .no' (decide_eq_false (fun ne => ne (rc.trans ok))) ⟨⟨trivial,of_decide_eq_true rfl⟩,trivial⟩
        (.slot (.assign (.jump .refl)))
    have tail := sibling_run u o c ⟨h.writing,h.mode,h.saved⟩ rfl
    refine tail.silent front ?_
    intro i off
    exact ite_eq_right (show i ≠ 50007 by have := off.2.1; omega)
  · rename_i bad
    exact (cleanup_run s c h).jump
      (.yes' (decide_eq_true (show s.mem 9987 ≠ 0 by omega)) ⟨⟨trivial,of_decide_eq_true rfl⟩,trivial⟩ .refl)

/-- Every return from the final descriptor close, not just the successful
publication trace. Its `Done` witness includes checks at the actual stores,
argument slots in order, and frames for caller data and packed names. -/
theorem run (s : St) (o : CommitReplies) (c : CleanReplies) (h : Ready s) :
    Done B.close_stage s (actions (info s) o c) (result (info s) o c (report s.mem)) := by
  have front : Run B.close_stage s B.stage_closed (reply (closeArgs s) c.close) [sys (closeArgs s) c.close] :=
    .slot (.slot (.sys _ .refl))
  have tail := closed (reply (closeArgs s) c.close) o c ⟨h.writing,h.mode,h.saved⟩ rfl
  rw [close_report] at tail
  exact tail.prepend front (close_rec s c.close) (close_frame s c.close)

end FormLang.Stage2.HostedFile.Commit
