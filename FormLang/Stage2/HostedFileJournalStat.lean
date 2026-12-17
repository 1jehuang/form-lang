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

private def statOp : Action → Option Nat
  | .io .write _ _ _ => some 1
  | .meta (.descriptor _) _ => some 5
  | .meta (.chmod _ _) _ => some 91
  | .meta (.sync _) _ => some 74
  | _ => none

/-- Project only the four relevant kernel call numbers, without interpreting replies. -/
def statPacket (e : Event) : Option Nat :=
  if e.command = 4 ∧ (e.before 9980 = 1 ∨ e.before 9980 = 5 ∨
      e.before 9980 = 91 ∨ e.before 9980 = 74) then some (e.before 9980) else none

private theorem stat_recorded (h : Recorded e op) : statPacket e = statOp op := by
  cases h with
  | pack | unpack => rfl
  | «meta» t r site args =>
    have nr : (sys t r).before 9980 = (LinuxMetadata.call t.mem site).number :=
      congrArg LinuxPort.Call.number args
    rw [statPacket,nr]
    cases site with
    | rename _ mode => cases mode <;> rfl
    | _ => rfl
  | io t r site fd size args =>
    have nr : (sys t r).before 9980 = (ioCall t.mem fd size site).number :=
      congrArg LinuxPort.Call.number args
    rw [statPacket,nr]
    cases site <;> rfl

private theorem stat_packets (h : Records es ops) : es.filterMap statPacket = ops.filterMap statOp := by
  induction h with
  | nil => rfl
  | cons head _ ih => simp only [List.filterMap_cons,stat_recorded head,ih]

private theorem outside (h : Records es ops) (empty : ops.filterMap statOp = []) : OutsideStats es := by
  intro e mem cmd
  rw [← not_or,← not_or,← not_or]
  intro hit
  have found : statPacket e = some (e.before 9980) := ite_eq_left ⟨cmd,hit⟩
  have member := List.mem_filterMap.mpr ⟨e,mem,found⟩
  rw [stat_packets h,empty] at member
  contradiction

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

private theorem after_data (bs : Bytes) (w : WriteReplies) :
    (Write.afterData 3 bs w).filterMap statOp = [] := by
  simp [Write.afterData,Commit.actions,Commit.siblingOps,Commit.targetOps,Commit.renameOps,
    Commit.cleanup,Clean.abortOps,Clean.closeOps,Clean.cleanupOps,Clean.unlinkOps,Clean.releaseOps,
    statActions,apply_ite (List.filterMap statOp),List.filterMap_cons,statOp]

/-- All attempts, even when an earlier error prevents reaching the second stat. -/
theorem stat_calls (post : Post m rd w t es) (prep : HostPath.prepare m = some (a,bs))
    (mode : m 50000 = 3) : es.filterMap statPacket =
      (if Write.opened 3 w.opening then [5] else []) ++
      if Write.started 3 w.opening then 1 ::
        if w.data.write.rc = bs.length then 91 ::
          if w.data.chmod.rc = 0 then 74 ::
            if w.data.sync.rc = 0 then [5] else []
          else []
        else []
      else [] := by
  have first : (Write.openActions 3 a w.opening).filterMap statOp =
      if Write.opened 3 w.opening then [5] else [] := by
    by_cases named : Write.named 3 w.opening = true <;>
      simp [Write.openActions,Open.checkActions,Write.nameActions,Open.createActions,statActions,
        apply_ite (List.filterMap statOp),List.filterMap_cons,statOp,Write.opened,named,← Nat.not_le]
    by_cases random : w.opening.random.rc = 16 <;> simp [random]
  rw [stat_packets post.records]
  simp [HostedFile.actions,(prepared prep).1,prep,mode,Write.actions,Header.packs,Path.packs,
    Write.narrowActions,Write.directoryActions,first,Write.afterOpen,Write.dataActions,after_data,
    Clean.abortOps,Clean.closeOps,Clean.cleanupOps,Clean.unlinkOps,Clean.releaseOps,statActions,
    apply_ite (List.filterMap statOp),List.filterMap_cons,statOp]

private theorem stat_actions (prep : HostPath.prepare m = some (a,bs)) (mode : m 50000 = 3)
    (start : Write.started 3 w.opening = true) :
    ∃ front, HostedFile.actions m rd w = front ++
      .meta (.descriptor w.opening.create.rc) w.opening.initial :: .unpack 55000 54003 1 4 ::
      (Write.dataActions 3 bs w ++ Write.afterData 3 bs w) ∧ front.filterMap statOp = [] := by
  have named := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp start).1).1
  obtain ⟨_,_,random,bound,regular⟩ := (Write.started_iff ..).mp start
  have initial := ((LinuxMetadata.regular_iff ..).mp regular).1
  let front := Header.packs m a ++ Write.narrowActions m bs ++ Open.checkActions w.opening ++
    Write.nameActions a w.opening ++ [.meta (.create w.opening.directory.rc) w.opening.create]
  refine ⟨front,?_,?_⟩
  · simp only [HostedFile.actions,(prepared prep).1,prep,mode,show ¬3 ≤ 2 by decide,ite_false,
      Write.actions,Write.directoryActions,Write.openActions,named,random,ne_eq,not_true_eq_false,
      Open.createActions,Nat.not_lt.mpr bound,Write.afterOpen,start,statActions,initial,ite_true,
      front,List.append_assoc,List.cons_append,List.nil_append]
  · simp [front,Header.packs,Path.packs,Write.narrowActions,Open.checkActions,Write.nameActions,
      statActions,apply_ite (List.filterMap statOp),List.filterMap_cons,statOp]

/-- Each successful return opens the next step. In particular the fchmod
and fsync argument and result words are available even on their error paths. -/
theorem stage_steps (post : Post m rd w t es) (prep : HostPath.prepare m = some (a,bs))
    (mode : m 50000 = 3) (start : Write.started 3 w.opening = true) :
    ∃ pre initial unpack write rest, es = pre ++ initial :: unpack :: write :: rest ∧
      OutsideStats pre ∧ FstatAt initial w.opening.create.rc w.opening.initial ∧
      unpack.command = 6 ∧ StageWriteAt write w.opening.create.rc bs.length w.data.write.rc ∧
      (w.data.write.rc = bs.length → ∃ chmod more, rest = chmod :: more ∧
        FchmodAt chmod w.opening.create.rc w.data.chmod.rc ∧
        (w.data.chmod.rc = 0 → ∃ sync last, more = sync :: last ∧
          StageCall sync 74 w.opening.create.rc w.data.sync.rc ∧
          (w.data.sync.rc = 0 → ∃ after tail, last = after :: tail ∧
            FstatAt after w.opening.create.rc w.data.after ∧ OutsideStats tail))) := by
  have records := post.records
  obtain ⟨_,eq,left⟩ := stat_actions (rd := rd) prep mode start
  rw [eq,Write.dataActions,List.cons_append] at records
  obtain ⟨pre,_,rfl,before,rest⟩ := cut records
  rcases rest with _ | @⟨initial,_,_,_,one,rest⟩
  rcases rest with _ | @⟨unpack,_,_,_,two,rest⟩
  rcases rest with _ | @⟨write,_,_,_,three,rest⟩
  refine ⟨pre,initial,unpack,write,_,rfl,outside before left,fstat_at one,by cases two; rfl,
    write_at three,fun written => ?_⟩
  rw [ite_eq_left written,List.cons_append] at rest
  rcases rest with _ | @⟨chmod,_,_,_,four,rest⟩
  refine ⟨chmod,_,rfl,chmod_at four,fun changed => ?_⟩
  rw [ite_eq_left changed,List.cons_append] at rest
  rcases rest with _ | @⟨sync,_,_,_,five,rest⟩
  refine ⟨sync,_,rfl,sync_at five,fun synced => ?_⟩
  rw [ite_eq_left synced,statActions,List.cons_append,List.cons_append] at rest
  rcases rest with _ | @⟨after,_,tail,_,six,rest⟩
  refine ⟨after,tail,rfl,fstat_at six,outside rest ?_⟩
  simp [after_data,apply_ite (List.filterMap statOp),List.filterMap_cons,statOp]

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
  obtain ⟨written,changed,synced⟩ := of_decide_eq_true wrote
  obtain ⟨pre,initial,unpack,write,_,eq,left,first,transfer,wr,next⟩ := stage_steps post prep mode start
  obtain ⟨chmod,_,rfl,permissions,next⟩ := next written
  obtain ⟨sync,_,rfl,flush,next⟩ := next changed
  obtain ⟨after,tail,rfl,last,right⟩ := next synced
  exact ⟨pre,initial,unpack,write,chmod,sync,after,tail,eq,first,transfer,wr,permissions,flush,
    last,left,right⟩

private theorem cut_stat {front tail : List Event} {initial unpack write chmod sync after : Event}
    (eq : es = front ++ initial :: unpack :: write :: chmod :: sync :: after :: tail)
    (cmd : write.command = 4) (nr : write.before 9980 = 1) :
    es = (front ++ [initial,unpack,write,chmod,sync]) ++ after :: tail ∧
      ∃ x ∈ front ++ [initial,unpack,write,chmod,sync], x.command = 4 ∧ x.before 9980 = 1 := by
  rw [List.append_assoc]
  exact ⟨eq,write,List.mem_append_right _
    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)),cmd,nr⟩

/-- An ordered witness suitable for a physical syscall observation at this cut. -/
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
  obtain ⟨pos,early⟩ := cut_stat eq wr.command wr.number
  exact ⟨_,after,tail,pos,stat.command,stat.number,stat.file,stat.buffer,stat.result,stat.words,early⟩

variable {pre tail : List Event}

private theorem after_sublist {ns : List Nat} (pos : es = pre ++ e :: tail) (cmd : e.command = 4)
    (nr : e.before 9980 = 5) (early : ∃ x ∈ pre, x.command = 4 ∧ x.before 9980 = 1)
    (rest : ns.Sublist (tail.filterMap statPacket)) :
    (1 :: 5 :: ns).Sublist (es.filterMap statPacket) := by
  obtain ⟨x,mem,call,one⟩ := early
  obtain ⟨left,right,eq⟩ := List.mem_iff_append.mp mem
  have write : statPacket x = some 1 := by simp [statPacket,call,one]
  have stat : statPacket e = some 5 := by simp [statPacket,cmd,nr]
  rw [pos,eq,List.append_assoc,List.cons_append]
  simp only [List.filterMap_append,List.filterMap_cons,write,stat]
  apply List.Sublist.trans _ (List.sublist_append_right _ _)
  apply List.Sublist.cons_cons
  exact (List.Sublist.cons_cons 5 rest).trans (List.sublist_append_right _ _)

/-- The occurrence criterion also recovers the success of the write, chmod
and sync. The post-write fstat itself need not have succeeded. -/
theorem after_stat_iff (post : Post m rd w t es) (prep : HostPath.prepare m = some (a,bs))
    (mode : m 50000 = 3) : Write.started 3 w.opening = true ∧ Write.wrote bs w.data = true ↔
      ∃ pre e tail, es = pre ++ e :: tail ∧ e.command = 4 ∧ e.before 9980 = 5 ∧
        ∃ x ∈ pre, x.command = 4 ∧ x.before 9980 = 1 := by
  constructor
  · rintro ⟨start,wrote⟩
    obtain ⟨pre,e,tail,pos,cmd,nr,_,_,_,_,early⟩ := after_stat post prep mode start wrote
    exact ⟨pre,e,tail,pos,cmd,nr,early⟩
  · rintro ⟨pre,e,tail,pos,cmd,nr,early⟩
    have sub := after_sublist pos cmd nr early (List.nil_sublist _)
    rw [stat_calls post prep mode] at sub
    by_cases start : Write.started 3 w.opening = true
    · rw [ite_eq_left (Bool.and_eq_true_iff.mp start).1,ite_eq_left start] at sub
      refine ⟨start,?_⟩
      simp only [Write.wrote,decide_eq_true_eq]
      split at sub
      · split at sub
        · split at sub
          · exact ⟨by assumption,by assumption,by assumption⟩
          · exact absurd sub (by decide)
        · exact absurd sub (by decide)
      · exact absurd sub (by decide)
    · rw [ite_eq_right start] at sub
      split at sub <;> exact absurd sub (by decide)

private theorem no_later_stat (post : Post m rd w t es) (prep : HostPath.prepare m = some (a,bs))
    (mode : m 50000 = 3) (pos : es = pre ++ e :: tail) (cmd : e.command = 4)
    (nr : e.before 9980 = 5) (early : ∃ x ∈ pre, x.command = 4 ∧ x.before 9980 = 1) :
    ∀ y ∈ tail, y.command = 4 → y.before 9980 ≠ 5 := by
  intro y mem call five
  have later : [5].Sublist (tail.filterMap statPacket) :=
    List.singleton_sublist.mpr (List.mem_filterMap.mpr ⟨y,mem,by simp [statPacket,call,five]⟩)
  have sub := after_sublist pos cmd nr early later
  obtain ⟨start,wrote⟩ := (after_stat_iff post prep mode).mpr ⟨_,_,_,pos,cmd,nr,early⟩
  obtain ⟨written,chmod,sync⟩ := of_decide_eq_true wrote
  rw [stat_calls post prep mode,ite_eq_left (Bool.and_eq_true_iff.mp start).1,
    ite_eq_left start,ite_eq_left written,ite_eq_left chmod,ite_eq_left sync] at sub
  exact absurd sub (by decide)

/-- Equality of *positions*, not only equality of the two event values.
The earlier-write test excludes the first stat even for identical replies. -/
theorem after_stat_unique {pre' tail' : List Event} {e' : Event} (post : Post m rd w t es)
    (prep : HostPath.prepare m = some (a,bs)) (mode : m 50000 = 3)
    (pos : es = pre ++ e :: tail) (cmd : e.command = 4) (nr : e.before 9980 = 5)
    (early : ∃ x ∈ pre, x.command = 4 ∧ x.before 9980 = 1)
    (pos' : es = pre' ++ e' :: tail') (cmd' : e'.command = 4) (nr' : e'.before 9980 = 5)
    (early' : ∃ x ∈ pre', x.command = 4 ∧ x.before 9980 = 1) :
    pre = pre' ∧ e = e' ∧ tail = tail' := by
  have eq := pos.symm.trans pos'
  suffices same : pre = pre' by
    rw [same] at eq
    exact ⟨same,List.cons.inj (List.append_cancel_left eq)⟩
  rcases List.append_eq_append_iff.mp eq with ⟨xs,h,k⟩ | ⟨xs,h,k⟩
  · cases xs with
    | nil => simp [h]
    | cons _ xs =>
      have later : e' ∈ tail := by rw [(List.cons.inj k).2]; simp
      exact absurd nr' (no_later_stat post prep mode pos cmd nr early e' later cmd')
  · cases xs with
    | nil => simp [h]
    | cons _ xs =>
      have later : e ∈ tail' := by rw [(List.cons.inj k).2]; simp
      exact absurd nr (no_later_stat post prep mode pos' cmd' nr' early' e later cmd)

/-- Recover both replies and the intervening calls at an externally selected
cut. No successful return, distinct reply, or distinct fd hypothesis is used. -/
theorem after_stat_at (post : Post m rd w t es) (prep : HostPath.prepare m = some (a,bs))
    (mode : m 50000 = 3) (pos : es = pre ++ e :: tail) (cmd : e.command = 4)
    (nr : e.before 9980 = 5) (early : ∃ x ∈ pre, x.command = 4 ∧ x.before 9980 = 1) :
    FstatAt e w.opening.create.rc w.data.after ∧ OutsideStats tail ∧
    ∃ front initial unpack write chmod sync, pre = front ++ [initial,unpack,write,chmod,sync] ∧
      OutsideStats front ∧ FstatAt initial w.opening.create.rc w.opening.initial ∧
      unpack.command = 6 ∧ StageWriteAt write w.opening.create.rc bs.length w.data.write.rc ∧
      FchmodAt chmod w.opening.create.rc w.data.chmod.rc ∧
      StageCall sync 74 w.opening.create.rc w.data.sync.rc := by
  obtain ⟨start,wrote⟩ := (after_stat_iff post prep mode).mpr ⟨_,_,_,pos,cmd,nr,early⟩
  obtain ⟨front,initial,unpack,write,chmod,sync,after,back,eq,first,transfer,wr,permissions,flush,
    last,left,right⟩ := stat_order post prep mode start wrote
  obtain ⟨pos',early'⟩ := cut_stat eq wr.command wr.number
  obtain ⟨same,rfl,rfl⟩ := after_stat_unique post prep mode pos cmd nr early pos' last.command
    last.number early'
  exact ⟨last,right,front,initial,unpack,write,chmod,sync,same,left,first,transfer,wr,permissions,flush⟩

end FormLang.Stage2.HostedFile.Journal
