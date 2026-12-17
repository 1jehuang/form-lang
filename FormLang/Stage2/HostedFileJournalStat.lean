import FormLang.Stage2.HostedFileJournalData

/-!
# The two descriptor stats of a mode-3 publication

Cut at the executed block, not at an event matching one of the two replies.
The close, commit and cleanup paths can include pathname stats, but never a
third descriptor stat. These are raw calls and response words, not claims
about the inode, the effects of a write or durability after fsync.
-/
namespace FormLang.Stage2.HostedFile.Journal
open Artifact (Bytes)
open HostPath (Parts)
open HostPort (Event)

structure StageCall (e : Event) (nr fd rc : Nat) : Prop where
  command : e.command = 4
  port : e.before 9999 = 4
  number : e.before 9980 = nr
  file : e.before 9981 = fd
  result : e.after 9987 = rc

structure FstatAt (e : Event) (fd : Nat) (r : Reply) : Prop extends StageCall e 5 fd r.rc where
  buffer : e.before 9982 = LinuxPort.addr 54000
  words : ∀ i < 18, e.after (54000+i) = r.words (54000+i)

structure StageWriteAt (e : Event) (fd count rc : Nat) : Prop extends StageCall e 1 fd rc where
  buffer : e.before 9982 = LinuxPort.addr 10000000
  size : e.before 9983 = count

structure FchmodAt (e : Event) (fd rc : Nat) : Prop extends StageCall e 91 fd rc where
  permissions : e.before 9982 = 384

/-- No write, fstat, fchmod or fsync. Argument slots of a transfer are stale. -/
def OutsideStats (es : List Event) : Prop :=
  ∀ e ∈ es, e.command = 4 → e.before 9980 ≠ 1 ∧ e.before 9980 ≠ 5 ∧
    e.before 9980 ≠ 91 ∧ e.before 9980 ≠ 74

variable {e : Event} {es : List Event} {ops : List Action} {op : Action}
  {r : Reply} {fd size : Nat}

private theorem fstat_at (h : Recorded e (.meta (.descriptor fd) r)) : FstatAt e fd r := by
  cases h with
  | «meta» _ _ _ args =>
    obtain ⟨nr,file,ptr,_⟩ := LinuxPort.Call.mk.inj args
    exact ⟨⟨rfl,rfl,nr,file,rfl⟩,ptr,fun i hi => sys_stat r (.inl nr) (by omega) (by omega)⟩

private theorem write_at (h : Recorded e (.io .write fd size r)) : StageWriteAt e fd size r.rc := by
  cases h with
  | io _ _ _ _ _ args =>
    obtain ⟨nr,file,ptr,count,_⟩ := LinuxPort.Call.mk.inj args
    exact ⟨⟨rfl,rfl,nr,file,rfl⟩,ptr,count⟩

private theorem chmod_at (h : Recorded e (.meta (.chmod fd (writeMode 3)) r)) :
    FchmodAt e fd r.rc := by
  cases h with
  | «meta» _ _ _ args =>
    obtain ⟨nr,file,mode,_⟩ := LinuxPort.Call.mk.inj args
    exact ⟨⟨rfl,rfl,nr,file,rfl⟩,mode⟩

private theorem sync_at (h : Recorded e (.meta (.sync fd) r)) : StageCall e 74 fd r.rc := by
  cases h with
  | «meta» _ _ _ args =>
    obtain ⟨nr,file,_⟩ := LinuxPort.Call.mk.inj args
    exact ⟨rfl,rfl,nr,file,rfl⟩

private def statOp : Action → Bool
  | .io .write _ _ _ | .meta (.descriptor _) _ | .meta (.chmod _ _) _ | .meta (.sync _) _ => true
  | _ => false

private def statEvent (e : Event) := e.command == 4 &&
  (e.before 9980 == 1 || e.before 9980 == 5 || e.before 9980 == 91 || e.before 9980 == 74)

private theorem stat_recorded (h : Recorded e op) : statEvent e = statOp op := by
  cases h with
  | pack | unpack => rfl
  | «meta» t r site args =>
    have nr : (sys t r).before 9980 = (LinuxMetadata.call t.mem site).number :=
      congrArg LinuxPort.Call.number args
    rw [statEvent,nr]
    cases site with
    | rename _ mode => cases mode <;> rfl
    | _ => rfl
  | io t r site fd size args =>
    have nr : (sys t r).before 9980 = (ioCall t.mem fd size site).number :=
      congrArg LinuxPort.Call.number args
    rw [statEvent,nr]
    cases site <;> rfl

private theorem outside (h : Records es ops) (empty : ops.filter statOp = []) : OutsideStats es := by
  intro e mem cmd
  obtain ⟨op,hit,rec⟩ := h.action mem
  have miss : statEvent e ≠ true := by
    rw [stat_recorded rec]
    intro yes
    have member := List.mem_filter.mpr ⟨hit,yes⟩
    rw [empty] at member
    contradiction
  simpa [statEvent,cmd,not_or,and_assoc] using miss

private theorem cut {front : List Action} (h : Records es (front ++ ops)) :
    ∃ pre tail, es = pre ++ tail ∧ Records pre front ∧ Records tail ops := by
  induction front generalizing es with
  | nil => exact ⟨[],es,rfl,.nil,h⟩
  | cons _ _ ih =>
    cases h with
    | cons head rest =>
      obtain ⟨pre,tail,rfl,left,right⟩ := ih rest
      exact ⟨_ :: pre,tail,rfl,.cons head left,right⟩

variable {m : Mem} {a : Parts} {bs : Bytes} {rd : ReadReplies} {w : WriteReplies} {t : St}

private theorem stat_actions (prep : HostPath.prepare m = some (a,bs)) (mode : m 50000 = 3)
    (start : Write.started 3 w.opening = true) (wrote : Write.wrote bs w.data = true) :
    ∃ front back, HostedFile.actions m rd w = front ++
      .meta (.descriptor w.opening.create.rc) w.opening.initial :: .unpack 55000 54003 1 4 ::
      .io .write w.opening.create.rc bs.length w.data.write ::
      .meta (.chmod w.opening.create.rc (writeMode 3)) w.data.chmod ::
      .meta (.sync w.opening.create.rc) w.data.sync ::
      .meta (.descriptor w.opening.create.rc) w.data.after :: back ∧
      front.filter statOp = [] ∧ back.filter statOp = [] := by
  have named := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp start).1).1
  obtain ⟨_,_,random,bound,regular⟩ := (Write.started_iff ..).mp start
  have initial := ((LinuxMetadata.regular_iff ..).mp regular).1
  obtain ⟨written,chmod,sync⟩ := of_decide_eq_true wrote
  let front := Header.packs m a ++ Write.narrowActions m bs ++ Open.checkActions w.opening ++
    Write.nameActions a w.opening ++ [.meta (.create w.opening.directory.rc) w.opening.create]
  let back := (if w.data.after.rc = 0 then [.unpack 55000 54003 1 4] else []) ++
    (if Write.checked 3 bs w then [.io .pread w.opening.create.rc bs.length w.data.pread] else []) ++
    Write.afterData 3 bs w
  refine ⟨front,back,?_,?_,?_⟩
  · simp only [HostedFile.actions,(prepared prep).1,prep,mode,show ¬3 ≤ 2 by decide,ite_false,
      Write.actions,Write.directoryActions,Write.openActions,named,random,ne_eq,not_true_eq_false,
      Open.createActions,Nat.not_lt.mpr bound,Write.afterOpen,start,Write.dataActions,written,chmod,
      sync,statActions,initial,ite_true,front,back,List.append_assoc,List.cons_append,List.nil_append]
  · simp [front,Header.packs,Path.packs,Write.narrowActions,Open.checkActions,Write.nameActions,
      statActions,apply_ite (List.filter statOp),statOp]
  · simp [back,Write.afterData,Commit.actions,Commit.siblingOps,Commit.targetOps,Commit.renameOps,
      Commit.cleanup,Clean.abortOps,Clean.closeOps,Clean.cleanupOps,Clean.unlinkOps,Clean.releaseOps,
      statActions,apply_ite (List.filter statOp),statOp]

/-- The unfiltered trace has this contiguous block. Even if the final stat
fails, all eighteen observed words belong to this occurrence. -/
theorem stat_order (post : Post m rd w t es) (prep : HostPath.prepare m = some (a,bs))
    (mode : m 50000 = 3) (start : Write.started 3 w.opening = true)
    (wrote : Write.wrote bs w.data = true) :
    ∃ pre initial unpack write chmod sync after tail,
      es = pre ++ initial :: unpack :: write :: chmod :: sync :: after :: tail ∧
      FstatAt initial w.opening.create.rc w.opening.initial ∧ unpack.command = 6 ∧
      StageWriteAt write w.opening.create.rc bs.length w.data.write.rc ∧
      FchmodAt chmod w.opening.create.rc w.data.chmod.rc ∧
      StageCall sync 74 w.opening.create.rc w.data.sync.rc ∧
      FstatAt after w.opening.create.rc w.data.after ∧ OutsideStats pre ∧ OutsideStats tail := by
  have records := post.records
  obtain ⟨_,_,eq,left,right⟩ := stat_actions (rd := rd) prep mode start wrote
  rw [eq] at records
  obtain ⟨pre,_,rfl,before,rest⟩ := cut records
  rcases rest with _ | @⟨initial,_,_,_,one,rest⟩
  rcases rest with _ | @⟨unpack,_,_,_,two,rest⟩
  rcases rest with _ | @⟨write,_,_,_,three,rest⟩
  rcases rest with _ | @⟨chmod,_,_,_,four,rest⟩
  rcases rest with _ | @⟨sync,_,_,_,five,rest⟩
  rcases rest with _ | @⟨after,_,tail,_,six,rest⟩
  exact ⟨pre,initial,unpack,write,chmod,sync,after,tail,rfl,fstat_at one,by cases two; rfl,
    write_at three,chmod_at four,sync_at five,fstat_at six,outside before left,outside rest right⟩

theorem after_stat (post : Post m rd w t es) (prep : HostPath.prepare m = some (a,bs))
    (mode : m 50000 = 3) (start : Write.started 3 w.opening = true)
    (wrote : Write.wrote bs w.data = true) :
    ∃ pre e tail, es = pre ++ e :: tail ∧ e.command = 4 ∧ e.before 9980 = 5 ∧
      e.before 9981 = w.opening.create.rc ∧ e.before 9982 = LinuxPort.addr 54000 ∧
      e.after 9987 = w.data.after.rc ∧
      (∀ i < 18, e.after (54000+i) = w.data.after.words (54000+i)) ∧
      ∃ x ∈ pre, x.command = 4 ∧ x.before 9980 = 1 := by
  obtain ⟨pre,initial,unpack,write,chmod,sync,after,tail,eq,_,_,wr,_,_,stat,_⟩ :=
    stat_order post prep mode start wrote
  refine ⟨pre ++ [initial,unpack,write,chmod,sync],after,tail,?_,stat.command,stat.number,stat.file,
    stat.buffer,stat.result,stat.words,write,by simp,wr.command,wr.number⟩
  rw [List.append_assoc]
  exact eq

end FormLang.Stage2.HostedFile.Journal
