import FormLang.Stage2.HostedFileJournal

/-!
# Mutation selectors for a prepared mode-3 publication

Filter the reached actions, including failed calls. This depends only on
the request and replies, not on a report or a model of filesystem effects.
-/
namespace FormLang.Stage2.HostedFile.Journal
open Artifact (Bytes)
open HostPath (Parts)

theorem admit (bs : Bytes) (w : WriteReplies) :
    Write.Admit 3 bs w ↔ moving bs w = true ∧ w.commit.rename.rc = 0 := by
  simp only [Write.Admit,Commit.ok,moving,Bool.and_eq_true,beq_iff_eq,and_assoc]

private theorem select_open (a : Parts) (o : OpenReplies) :
    (Write.openActions 3 a o).filterMap mutation =
      if creating o then [.create o.directory.rc o.create.rc] else [] := by
  by_cases named : Write.named 3 o = true <;>
    simp [Write.openActions,Open.checkActions,Write.nameActions,Open.createActions,
      statActions,apply_ite (List.filterMap mutation),List.filterMap_cons,mutation,creating,named]

private theorem select_data (bs : Bytes) (w : WriteReplies) :
    (Write.dataActions 3 bs w).filterMap mutation =
      [.write w.opening.create.rc bs.length w.data.write.rc] := by
  simp [Write.dataActions,statActions,apply_ite (List.filterMap mutation),
    List.filterMap_cons,mutation]

private theorem select_cleanup (parent : Nat) (id : NativeFileProtocol.Identity) (c : CleanReplies) :
    (Clean.cleanupOps parent (some id) c).filterMap mutation =
      if Clean.same id c.inspect then [.unlink parent c.unlink.rc] else [] := by
  simp [Clean.cleanupOps,Clean.unlinkOps,Clean.releaseOps,statActions,
    apply_ite (List.filterMap mutation),List.filterMap_cons,mutation]

private theorem select_commit (a : Commit.Info) (o : CommitReplies) (c : CleanReplies) :
    (Commit.actions a o c).filterMap mutation =
      (if c.close.rc == 0 && Commit.eligible a o then [.rename a.parent o.rename.rc] else []) ++
      (if !Commit.ok a o c &&
          (!(c.close.rc == 0 && o.sibling.regular && !Clean.same a.stage o.sibling) &&
            Clean.same a.stage c.inspect) then [.unlink a.parent c.unlink.rc] else []) := by
  simp [Commit.actions,Commit.siblingOps,Commit.targetOps,Commit.renameOps,Commit.cleanup,
    Clean.closeOps,Clean.releaseOps,statActions,apply_ite (List.filterMap mutation),
    List.filterMap_cons,mutation,select_cleanup,Commit.ok,Commit.eligible]
  by_cases closed : c.close.rc = 0
  · by_cases same : Clean.same a.stage o.sibling = true
    · by_cases agreed : Commit.agrees a.prior o.target = true
      · by_cases moved : o.rename.rc = 0 <;> simp [closed,same,agreed,moved]
      · simp [closed,same,agreed]
    · -- A regular sibling with a different identity goes straight to release.
      cases o.sibling.regular <;> simp [closed,same]
  · simp [closed]

private theorem select_after_data (bs : Bytes) (w : WriteReplies)
    (start : Write.started 3 w.opening = true) :
    (Write.afterData 3 bs w).filterMap mutation =
      (if moving bs w then [.rename w.opening.directory.rc w.commit.rename.rc] else []) ++
      (if cleaning bs w then [.unlink w.opening.directory.rc w.clean.unlink.rc] else []) := by
  obtain ⟨opened,regular⟩ := Bool.and_eq_true_iff.mp start
  by_cases staged : Write.staged 3 bs w = true
  · simp only [Write.afterData,staged,ite_true,cleaning,moving,start,opened,
      regular,Bool.true_and,Bool.not_true,Bool.false_or]
    exact select_commit (Write.handles 3 bs w.opening) w.commit w.clean
  · simp [Write.afterData,staged,Clean.abortOps,Clean.closeOps,select_cleanup,Write.handles,
      cleaning,moving,opened,regular,List.filterMap_cons,mutation]

private theorem select_directory (a : Parts) (bs : Bytes) (w : WriteReplies) :
    (Write.directoryActions 3 a bs w).filterMap mutation = script bs w := by
  simp only [Write.directoryActions,List.filterMap_append,select_open,script,List.append_assoc]
  by_cases start : Write.started 3 w.opening = true
  · simp only [Write.afterOpen,start,ite_true,List.filterMap_append,select_data,
      select_after_data bs w start]
  · by_cases opened : Write.opened 3 w.opening = true
    · -- No identity was saved before the failed initial descriptor stat.
      have bad : w.opening.initial.regular = false := by
        simpa [Write.started,opened] using start
      simp [Write.afterOpen,start,opened,bad,Clean.abortOps,Clean.closeOps,Clean.cleanupOps,
        Clean.unlinkOps,Clean.releaseOps,List.filterMap_cons,mutation,cleaning,moving]
    · simp [Write.afterOpen,start,opened,Clean.releaseOps,apply_ite (List.filterMap mutation),
        List.filterMap_cons,mutation,cleaning,moving]

theorem script_eq {m : Mem} {rd : ReadReplies} {w : WriteReplies} {a : Parts} {bs : Bytes}
    (prep : HostPath.prepare m = some (a,bs)) (mode : m 50000 = 3) :
    (HostedFile.actions m rd w).filterMap mutation = script bs w := by
  simp [HostedFile.actions,(prepared prep).1,prep,mode,Write.actions,Header.packs,Path.packs,
    Write.narrowActions,apply_ite (List.filterMap mutation),List.filterMap_cons,mutation,
    select_directory]

end FormLang.Stage2.HostedFile.Journal
