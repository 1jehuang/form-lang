import FormLang.Stage2.HostedFileJournalScript
import FormLang.Stage2.HostedFileJournalPacket

/-!
# Descriptor lifetimes in a prepared mode-3 publication

Both close sites have the same ABI. Their roles come from occurrences in
`Records`, not from assuming different descriptor numbers. We count attempts,
including failures. The OS meaning of a returned descriptor, whether a failed
close consumed it, and effects of other processes remain external.
-/
namespace FormLang.Stage2.HostedFile.Journal
open Artifact (Bytes)
open HostPort (Event)
open HostPath (Parts)
open LinuxPort (Call)

/-- The two words of interest at close(2). Transfers may have stale syscall
arguments, so the command is checked before using the argument bank. -/
def closePacket (e : Event) : Option (Nat × Nat) :=
  if e.command = 4 ∧ e.before 9980 = 3 then some (e.before 9981,e.after 9987) else none

def closeAction : Action → Option (Nat × Nat)
  | .io .close fd _ r => some (fd,r.rc)
  | .meta (.release parent) r => some (parent,r.rc)
  | _ => none

variable {e : Event} {op : Action} {fd rc : Nat} {es : List Event} {ops : List Action}

theorem closePacket_iff : closePacket e = some (fd,rc) ↔
    e.command = 4 ∧ e.before 9980 = 3 ∧ e.before 9981 = fd ∧ e.after 9987 = rc := by
  simp [closePacket,and_assoc]

theorem close_recorded (h : Recorded e op) : closePacket e = closeAction op := by
  cases h with
  | pack | unpack => rfl
  | «meta» s r site args =>
    have nr : (sys s r).before 9980 = (LinuxMetadata.call s.mem site).number :=
      congrArg Call.number args
    have arg : (sys s r).before 9981 = (LinuxMetadata.call s.mem site).arg1 :=
      congrArg Call.arg1 args
    simp only [closePacket,nr,arg]
    cases site with
    | rename _ mode => cases mode <;> rfl
    | _ => rfl
  | io s r site fd size args =>
    have nr : (sys s r).before 9980 = (ioCall s.mem fd size site).number :=
      congrArg Call.number args
    have arg : (sys s r).before 9981 = (ioCall s.mem fd size site).arg1 :=
      congrArg Call.arg1 args
    simp only [closePacket,nr,arg]
    cases site <;> rfl

theorem close_packets (h : Records es ops) : es.filterMap closePacket = ops.filterMap closeAction := by
  induction h with
  | nil => rfl
  | cons head _ ih => simp only [List.filterMap_cons,close_recorded head,ih]

/-- The action retains the site even if the two calls have identical words. -/
structure CloseAt (e : Event) (op : Action) (fd rc : Nat) : Prop where
  record : Recorded e op
  command : e.command = 4
  port : e.before 9999 = 4
  number : e.before 9980 = 3
  file : e.before 9981 = fd
  result : e.after 9987 = rc

theorem CloseAt.packet (h : CloseAt e op fd rc) : closePacket e = some (fd,rc) :=
  closePacket_iff.mpr ⟨h.command,h.number,h.file,h.result⟩

theorem identify_close (h : Recorded e op) (hit : closeAction op = some (fd,rc)) :
    CloseAt e op fd rc := by
  obtain ⟨cmd,nr,arg,result⟩ := closePacket_iff.mp ((close_recorded h).trans hit)
  refine ⟨h,cmd,?_,nr,arg,result⟩
  cases h with
  | pack | unpack => cases hit
  | «meta» | io => rfl

/-- Cut at a specified action occurrence, not a search for a matching fd. -/
private theorem cut_action {pre post : List Action} (h : Records es (pre ++ op :: post)) :
    ∃ left ev right, es = left ++ ev :: right ∧
      Records left pre ∧ Recorded ev op ∧ Records right post := by
  induction pre generalizing es with
  | nil =>
    cases h with
    | cons head tail => exact ⟨[],_,_,rfl,.nil,head,tail⟩
  | cons _ _ ih =>
    cases h with
    | cons head tail =>
      obtain ⟨left,ev,right,rfl,before,one,after⟩ := ih tail
      exact ⟨_ :: left,ev,right,rfl,.cons head before,one,after⟩

/-- Between stage close and parent release, every continuation is close-free.
The release is the last *action*, not merely the last selected packet. -/
private def Ending (p : Nat) (c : CleanReplies) (xs : List Action) : Prop :=
  ∃ mid, xs = mid ++ [.meta (.release p) c.release] ∧ mid.filterMap closeAction = []

private theorem ending_release (p : Nat) (c : CleanReplies) : Ending p c (Clean.releaseOps p c) :=
  ⟨[],rfl,rfl⟩

private theorem ending_stat {p : Nat} {c : CleanReplies} {site : LinuxMetadata.Site} {r : Reply}
    (skip : closeAction (.meta site r) = none) (rest : Ending p c ops) :
    Ending p c (statActions site r ++ ops) := by
  obtain ⟨mid,rfl,none⟩ := rest
  refine ⟨statActions site r ++ mid,(List.append_assoc ..).symm,?_⟩
  rw [statActions,List.filterMap_append,none,List.filterMap_cons,skip]
  by_cases ok : r.rc = 0 <;> simp [ok,List.filterMap_cons,closeAction]

private theorem ending_cleanup (p : Nat) (saved : Option NativeFileProtocol.Identity) (c : CleanReplies) :
    Ending p c (Clean.cleanupOps p saved c) := by
  have unlink : Ending p c (Clean.unlinkOps p c) := ⟨[.meta (.unlink p) c.unlink],rfl,rfl⟩
  cases saved with
  | none => exact unlink
  | some id =>
    rw [Clean.cleanupOps]
    apply ending_stat rfl
    split
    · exact unlink
    · exact ending_release ..

private theorem ending_commit (a : Commit.Info) (o : CommitReplies) (c : CleanReplies) :
    Ending a.parent c (Commit.siblingOps a o c) := by
  have cleanup : Ending a.parent c (Commit.cleanup a c) := ending_cleanup ..
  rw [Commit.siblingOps]
  apply ending_stat rfl
  split
  · rw [Commit.targetOps]
    apply ending_stat rfl
    split
    · rw [Commit.renameOps]
      have tail : Ending a.parent c
          (if o.rename.rc = 0 then Clean.releaseOps a.parent c else Commit.cleanup a c) := by
        split
        · exact ending_release ..
        · exact cleanup
      obtain ⟨mid,eq,none⟩ := tail
      rw [eq]
      exact ⟨_ :: mid,rfl,none⟩
    · exact cleanup
  · split
    · exact ending_release ..
    · exact cleanup

/-- The mutation script cut just before the stage close. A failed create
is still an attempt, but will have no stage close. -/
def beforeClose (bs : Bytes) (w : WriteReplies) : List Mutation :=
  let o := w.opening
  (if creating o then [.create o.directory.rc o.create.rc] else []) ++
  (if Write.started 3 o then [.write o.create.rc bs.length w.data.write.rc] else [])

def afterClose (bs : Bytes) (w : WriteReplies) : List Mutation :=
  let p := w.opening.directory.rc
  (if moving bs w then [.rename p w.commit.rename.rc] else []) ++
  (if cleaning bs w then [.unlink p w.clean.unlink.rc] else [])

theorem script_split (bs : Bytes) (w : WriteReplies) :
    script bs w = beforeClose bs w ++ afterClose bs w := by
  simp only [script,beforeClose,afterClose,List.append_assoc]

private def front (m : Mem) (a : Parts) (bs : Bytes) (w : WriteReplies) : List Action :=
  Header.packs m a ++ Write.narrowActions m bs ++ Write.openActions 3 a w.opening ++
    (if Write.started 3 w.opening then Write.dataActions 3 bs w else [])

private theorem front_no_close (m : Mem) (a : Parts) (bs : Bytes) (w : WriteReplies) :
    (front m a bs w).filterMap closeAction = [] := by
  simp [front,Header.packs,Path.packs,Write.narrowActions,Write.openActions,Open.checkActions,
    Write.nameActions,Open.createActions,Write.dataActions,statActions,List.filterMap_cons,
    apply_ite (List.filterMap closeAction),closeAction]

private theorem front_mutations (m : Mem) (a : Parts) (bs : Bytes) (w : WriteReplies) :
    (front m a bs w).filterMap mutation = beforeClose bs w := by
  by_cases named : Write.named 3 w.opening = true <;>
    simp [front,Header.packs,Path.packs,Write.narrowActions,Write.openActions,Open.checkActions,
      Write.nameActions,Open.createActions,Write.dataActions,statActions,List.filterMap_cons,
      apply_ite (List.filterMap mutation),mutation,beforeClose,creating,named]

variable {m : Mem} {a : Parts} {bs : Bytes} {rd : ReadReplies} {w : WriteReplies} {t : St}

private theorem opened_actions (prep : HostPath.prepare m = some (a,bs)) (mode : m 50000 = 3)
    (opened : Write.opened 3 w.opening = true) :
    ∃ tail, HostedFile.actions m rd w = front m a bs w ++
      .io .close w.opening.create.rc bs.length w.clean.close :: tail ∧
      Ending w.opening.directory.rc w.clean tail := by
  simp only [HostedFile.actions,(prepared prep).1,prep,mode,show ¬3 ≤ 2 by decide,ite_false,
    Write.actions,Write.directoryActions,front,List.append_assoc,Write.afterOpen,opened,ite_true,
    Write.afterData,Commit.actions,Clean.abortOps,Clean.closeOps,List.singleton_append]
  split
  · split
    · refine ⟨_,rfl,?_⟩
      split
      · exact ending_commit ..
      · exact ending_cleanup ..
    · exact ⟨_,rfl,ending_cleanup ..⟩
  · exact ⟨_,rfl,ending_cleanup ..⟩

private theorem unopened_actions (prep : HostPath.prepare m = some (a,bs)) (mode : m 50000 = 3)
    (miss : Write.opened 3 w.opening ≠ true) :
    HostedFile.actions m rd w = front m a bs w ++
      (if w.opening.directory.rc ≤ 2147483647 then Clean.releaseOps w.opening.directory.rc w.clean
       else []) := by
  simp [HostedFile.actions,(prepared prep).1,prep,mode,Write.actions,Write.directoryActions,
    front,Write.afterOpen,Write.started,miss,List.append_assoc,← Nat.not_le]

/-- A stage descriptor exists when create was reached and its return word
passed the fd bound. In particular the initial fstat is *not* a premise. -/
theorem opened_iff_create (o : OpenReplies) :
    Write.opened 3 o = true ↔ creating o = true ∧ o.create.rc ≤ 2147483647 := by
  simp only [Write.opened,creating,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq,and_assoc]

/-- Cut the original dialogue twice. All creates and writes precede stage
close. All renames and unlinks lie strictly between the two calls, and
there is no event of any kind after release. Neither close is retried. -/
theorem stage_close_order (post : Post m rd w t es) (prep : HostPath.prepare m = some (a,bs))
    (mode : m 50000 = 3) (opened : Write.opened 3 w.opening = true) :
    ∃ pre close mid release, es = pre ++ close :: (mid ++ [release]) ∧
      CloseAt close (.io .close w.opening.create.rc bs.length w.clean.close)
        w.opening.create.rc w.clean.close.rc ∧
      CloseAt release (.meta (.release w.opening.directory.rc) w.clean.release)
        w.opening.directory.rc w.clean.release.rc ∧
      pre.filterMap closePacket = [] ∧ mid.filterMap closePacket = [] ∧
      pre.filterMap packet = beforeClose bs w ∧ mid.filterMap packet = afterClose bs w := by
  obtain ⟨_,eq,ops,rfl,quiet⟩ := opened_actions (rd := rd) prep mode opened
  have records := post.records
  rw [eq] at records
  obtain ⟨pre,close,_,rfl,left,one,rest⟩ := cut_action records
  obtain ⟨mid,release,_,rfl,right,last,done⟩ := cut_action rest
  cases done
  refine ⟨pre,close,mid,release,rfl,identify_close one rfl,identify_close last rfl,
    (close_packets left).trans (front_no_close ..),(close_packets right).trans quiet,
    (packets left).trans (front_mutations ..),(packets right).trans ?_⟩
  have all := script_eq (rd := rd) (w := w) prep mode
  simp only [eq,List.filterMap_append,front_mutations,List.filterMap_cons,mutation,
    List.filterMap_nil,List.append_nil,script_split] at all
  exact List.append_cancel_left all

/-- A successful parent open always has a final release, even when naming
or creation fails. The only possible earlier close is the stage close. -/
theorem release_last (post : Post m rd w t es) (prep : HostPath.prepare m = some (a,bs))
    (mode : m 50000 = 3) (parent : w.opening.directory.rc ≤ 2147483647) :
    ∃ pre release, es = pre ++ [release] ∧
      CloseAt release (.meta (.release w.opening.directory.rc) w.clean.release)
        w.opening.directory.rc w.clean.release.rc ∧
      pre.filterMap closePacket =
        if Write.opened 3 w.opening then [(w.opening.create.rc,w.clean.close.rc)] else [] := by
  by_cases opened : Write.opened 3 w.opening = true
  · obtain ⟨pre,close,mid,release,eq,one,last,left,right,_⟩ := stage_close_order post prep mode opened
    refine ⟨pre ++ close :: mid,release,?_,last,?_⟩
    · simp only [eq,List.append_assoc,List.cons_append]
    · simp [one.packet,opened,left,right]
  · have records := post.records
    rw [unopened_actions prep mode opened,ite_eq_left parent,Clean.releaseOps] at records
    obtain ⟨pre,release,_,rfl,left,last,done⟩ := cut_action records
    cases done
    rw [ite_eq_right opened]
    exact ⟨pre,release,rfl,identify_close last rfl,(close_packets left).trans (front_no_close ..)⟩

/-- The complete ordered ABI close list. Equal pairs still occupy separate
positions. Unreached reply words cannot add a spurious close. -/
theorem closes_eq (post : Post m rd w t es) (prep : HostPath.prepare m = some (a,bs))
    (mode : m 50000 = 3) :
    es.filterMap closePacket =
      (if Write.opened 3 w.opening then [(w.opening.create.rc,w.clean.close.rc)] else []) ++
      (if w.opening.directory.rc ≤ 2147483647 then [(w.opening.directory.rc,w.clean.release.rc)]
       else []) := by
  by_cases parent : w.opening.directory.rc ≤ 2147483647
  · obtain ⟨pre,release,eq,last,left⟩ := release_last post prep mode parent
    simp [eq,last.packet,left,parent]
  · have miss : Write.opened 3 w.opening ≠ true := by simp [Write.opened,Write.named,parent]
    rw [close_packets post.records,unopened_actions prep mode miss,ite_eq_right parent,
      List.append_nil,front_no_close,ite_eq_right miss,ite_eq_right parent]
    rfl

theorem parent_release_iff (post : Post m rd w t es) (prep : HostPath.prepare m = some (a,bs))
    (mode : m 50000 = 3) :
    (∃ pre release, es = pre ++ [release] ∧
      CloseAt release (.meta (.release w.opening.directory.rc) w.clean.release)
        w.opening.directory.rc w.clean.release.rc) ↔ w.opening.directory.rc ≤ 2147483647 := by
  constructor
  · rintro ⟨pre,release,eq,last⟩
    by_cases ok : w.opening.directory.rc ≤ 2147483647
    · exact ok
    have h := closes_eq post prep mode
    simp [eq,last.packet,Write.opened,Write.named,ok] at h
  · intro parent
    obtain ⟨pre,release,eq,last,_⟩ := release_last post prep mode parent
    exact ⟨pre,release,eq,last⟩

theorem stage_close_iff (post : Post m rd w t es) (prep : HostPath.prepare m = some (a,bs))
    (mode : m 50000 = 3) :
    es.filterMap closePacket = [(w.opening.create.rc,w.clean.close.rc),
      (w.opening.directory.rc,w.clean.release.rc)] ↔ Write.opened 3 w.opening = true := by
  rw [closes_eq post prep mode]
  by_cases parent : w.opening.directory.rc ≤ 2147483647
  · cases Write.opened 3 w.opening <;> simp [parent]
  · simp [Write.opened,Write.named,parent]

end FormLang.Stage2.HostedFile.Journal
