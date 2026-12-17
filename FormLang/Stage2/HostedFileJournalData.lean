import FormLang.Stage2.HostedFileJournalScript

/-!
# The pread64 occurrence in a prepared mode-3 journal

Select the attempted readback, even on a short transfer or an error. The
post-call words come from the recorded reply, not an assumption about what
was stored on disk. The endpoint is included even for an aligned or empty file.
-/
namespace FormLang.Stage2.HostedFile.Journal
open Artifact (Bytes)
open HostPath (Parts)
open HostPort (Event)

def probing (bs : Bytes) (w : WriteReplies) :=
  Write.started 3 w.opening && Write.wrote bs w.data && Write.checked 3 bs w

private def preadOp : Action → Bool
  | .io .pread _ _ _ => true
  | _ => false

private def preadEvent (e : Event) := e.command == 4 && e.before 9980 == 17

private theorem guards (p q : Prop) [Decidable p] [Decidable q] (ops : List Action) :
    (if p then (if q then ops else []) else []) = if p ∧ q then ops else [] := by
  by_cases h : p <;> simp [h]

private theorem pread_after_open (bs : Bytes) (w : WriteReplies) :
    (Write.afterOpen 3 bs w).filter preadOp =
      if probing bs w then [.io .pread w.opening.create.rc bs.length w.data.pread] else [] := by
  simp [Write.afterOpen,Write.dataActions,Write.afterData,Commit.actions,Commit.siblingOps,
    Commit.targetOps,Commit.renameOps,Commit.cleanup,Clean.abortOps,Clean.closeOps,
    Clean.cleanupOps,Clean.unlinkOps,Clean.releaseOps,statActions,apply_ite (List.filter preadOp),
    List.filter_cons,preadOp,probing,Write.wrote,guards,and_assoc]

variable {m : Mem} {a : Parts} {bs : Bytes} {rd : ReadReplies} {w : WriteReplies} {s : St}
  {es pre after : List Event} {e : Event}

private theorem pread_actions (prep : HostPath.prepare m = some (a,bs)) (mode : m 50000 = 3) :
    (HostedFile.actions m rd w).filter preadOp =
      if probing bs w then [.io .pread w.opening.create.rc bs.length w.data.pread] else [] := by
  simp [HostedFile.actions,(prepared prep).1,prep,mode,Write.actions,Header.packs,Path.packs,
    Write.narrowActions,Write.directoryActions,Write.openActions,Open.checkActions,
    Write.nameActions,Open.createActions,statActions,apply_ite (List.filter preadOp),
    preadOp,pread_after_open]

private theorem pread_recorded {op : Action} (h : Recorded e op) : preadEvent e = preadOp op := by
  cases h with
  | pack | unpack => rfl
  | «meta» t r site args =>
    have nr : (sys t r).before 9980 = (LinuxMetadata.call t.mem site).number :=
      congrArg LinuxPort.Call.number args
    rw [preadEvent,nr]
    cases site with
    | rename _ mode => cases mode <;> rfl
    | _ => rfl
  | io t r site fd size args =>
    have nr : (sys t r).before 9980 = (ioCall t.mem fd size site).number :=
      congrArg LinuxPort.Call.number args
    rw [preadEvent,nr]
    cases site <;> rfl

private theorem pread_filter {ops : List Action} (h : Records es ops) :
    Records (es.filter preadEvent) (ops.filter preadOp) := by
  induction h with
  | nil => exact .nil
  | @cons e op _ _ head _ ih =>
    rw [List.filter_cons,List.filter_cons,pread_recorded head]
    split
    · exact .cons head ih
    · exact ih

private theorem pread_records (post : Post m rd w s es) (prep : HostPath.prepare m = some (a,bs))
    (mode : m 50000 = 3) : Records (es.filter preadEvent)
      (if probing bs w then [.io .pread w.opening.create.rc bs.length w.data.pread] else []) := by
  rw [← pread_actions (rd := rd) prep mode]
  exact pread_filter post.records

private theorem pread_hit (post : Post m rd w s es) (prep : HostPath.prepare m = some (a,bs))
    (mode : m 50000 = 3) (pos : es = pre ++ e :: after) (cmd : e.command = 4)
    (nr : e.before 9980 = 17) : probing bs w = true ∧
      Recorded e (.io .pread w.opening.create.rc bs.length w.data.pread) := by
  have mem : e ∈ es := List.mem_iff_append.mpr ⟨_,_,pos⟩
  have hit : preadEvent e = true := by simp [preadEvent,cmd,nr]
  obtain ⟨op,selected,rec⟩ := (pread_records post prep mode).action (List.mem_filter.mpr ⟨mem,hit⟩)
  split at selected
  · cases List.mem_singleton.mp selected
    exact ⟨by assumption,rec⟩
  · contradiction

/-- Readback is attempted exactly when the open, write, chmod, sync and
descriptor checks have passed. No assumption on the read result is needed. -/
theorem probing_iff (post : Post m rd w s es) (prep : HostPath.prepare m = some (a,bs))
    (mode : m 50000 = 3) : probing bs w = true ↔
      ∃ pre e after, es = pre ++ e :: after ∧ e.command = 4 ∧ e.before 9980 = 17 := by
  constructor
  · intro reached
    have records := pread_records post prep mode
    rw [ite_eq_left reached] at records
    obtain ⟨ev,mem,_⟩ := records.event List.mem_cons_self
    obtain ⟨mem,hit⟩ := List.mem_filter.mp mem
    obtain ⟨before,tail,pos⟩ := List.mem_iff_append.mp mem
    exact ⟨before,ev,tail,pos,by simpa only [preadEvent,Bool.and_eq_true,beq_iff_eq] using hit⟩
  · rintro ⟨_,_,_,pos,cmd,nr⟩
    exact (pread_hit post prep mode pos cmd nr).1

/-- The arguments, raw return and private post-call buffer at this occurrence.
No interpretation of the descriptor, return code or file contents is assumed. -/
theorem pread_at (post : Post m rd w s es) (prep : HostPath.prepare m = some (a,bs))
    (mode : m 50000 = 3) (pos : es = pre ++ e :: after) (cmd : e.command = 4)
    (nr : e.before 9980 = 17) :
    e.before 9981 = w.opening.create.rc ∧ e.before 9982 = LinuxPort.addr 12000000 ∧
    e.before 9983 = bs.length ∧ e.before 9984 = 0 ∧ e.after 9987 = w.data.pread.rc ∧
    ∀ i ≤ bs.length / 8, e.after (12000000+i) = w.data.pread.words (12000000+i) := by
  have cap : bs.length ≤ 8388608 := by
    rw [(prepared prep).2.2]; exact (HostPath.prepare_exact.mp prep).header.2.2.1
  cases (pread_hit post prep mode pos cmd nr).2 with
  | io t _ _ _ _ args =>
    obtain ⟨_,fd,ptr,size,off,_⟩ := LinuxPort.Call.mk.inj args
    refine ⟨fd,ptr,size,off,rfl,fun i hi => ?_⟩
    change (if 12000000+i = 9987 then w.data.pread.rc
      else kernel (sys t w.data.pread).before w.data.pread (12000000+i)) = _
    rw [ite_eq_right (by omega),kernel,nr,ite_eq_right (by decide),ite_eq_right (by decide),
      ite_eq_right (by decide),ite_eq_left rfl,ite_eq_left (by omega)]

private theorem lone_prefix {α : Type} {p : α → Bool} {xs left right : List α} {x : α}
    (one : (xs.filter p).length = 1) (pos : xs = left ++ x :: right) (hit : p x = true) :
    xs.takeWhile (fun y => !p y) = left := by
  subst xs
  rw [List.filter_append,List.filter_cons_of_pos hit,List.length_append,List.length_cons] at one
  have none : left.filter p = [] := List.length_eq_zero_iff.mp (by omega)
  clear one
  induction left with
  | nil => simp [hit]
  | cons y left ih =>
    cases h : p y with
    | true => simp [h] at none
    | false =>
      rw [List.filter_cons_of_neg (by simp [h])] at none
      simp [h,ih none]

/-- Unique as a list occurrence, not just up to equality of packet values. -/
theorem pread_unique {pre' after' : List Event} {e' : Event} (post : Post m rd w s es)
    (prep : HostPath.prepare m = some (a,bs)) (mode : m 50000 = 3)
    (pos : es = pre ++ e :: after) (cmd : e.command = 4) (nr : e.before 9980 = 17)
    (pos' : es = pre' ++ e' :: after') (cmd' : e'.command = 4) (nr' : e'.before 9980 = 17) :
    pre = pre' ∧ e = e' ∧ after = after' := by
  have one := (pread_records post prep mode).length
  rw [ite_eq_left (pread_hit post prep mode pos cmd nr).1,List.length_singleton] at one
  have left := lone_prefix one pos (by simp [preadEvent,cmd,nr])
  have right := lone_prefix one pos' (by simp [preadEvent,cmd',nr'])
  have same := left.symm.trans right
  rw [← same] at pos'
  exact ⟨same,List.cons.inj (List.append_cancel_left (pos.symm.trans pos'))⟩

end FormLang.Stage2.HostedFile.Journal
