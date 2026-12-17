import FormLang.Stage2.HostedFileWritePrepare
import FormLang.Stage2.HostedFileData
import FormLang.Stage2.HostedFileCommit

/-! The stage fd was exclusively opened. Convert the *actual* write, mode,
fsync, stat and inclusive pread checks into packet-only decisions on the
prepared bytes. Join both close sites to the same terminal result type. -/
namespace FormLang.Stage2.HostedFile.Write
open HostPort
open Artifact (Bytes)

abbrev Late (i : Nat) : Prop :=
  Caller i ∨ (51000 ≤ i ∧ i < 54000) ∨ (10000000 ≤ i ∧ i < 12000000)

def Finished (p : Cursor) (s : St) (ops : List Action) (r : Report) : Prop :=
  ∃ t es, Run p s B.halt t es ∧ Records es ops ∧ report t.mem = r ∧
    ∀ i, Late i → Keeps s t es i

structure Live (mode : Nat) (bs : Bytes) (o : OpenReplies) (s : St) : Prop where
  lo : 2 < mode
  hi : mode ≤ 5
  op : s.regs R.mode = mode
  size : s.regs R.size = bs.length
  measured : Measured s
  parent : s.regs R.parent = o.directory.rc
  fd : s.regs R.fd = o.create.rc
  prior : Commit.prior s = previous o
  stage : (s.mem 54000,s.mem 54001) = o.initial.fields.id
  status : report s.mem = .fail 7
  padded : ∀ i ≤ bs.length/8, s.mem (10000000+i) = HostPacking.paddedWord bs i

variable {s t : St} {es : List Event} {mode : Nat} {bs : Bytes} {w : WriteReplies}
  {p : Cursor} {ops : List Action} {r : Report}

theorem late_away {i : Nat} (h : Late i) : Clean.Away i ∧ (i < 12000000 ∨ 14000000 ≤ i) := by
  unfold Clean.Away
  rcases h with h | h | h
  · obtain ⟨_,_,_,_,_⟩ := h; omega
  · omega
  · omega

theorem finished (h : Clean.Done p s ops r) : Finished p s ops r := by
  obtain ⟨t,es,run,rec,frame,status⟩ := h
  exact ⟨_,_,run,rec,status,fun i hi => frame _ (late_away hi).1⟩

namespace Live
variable (h : Live mode bs w.opening s)
include h

theorem checked_eq : Data.checked s w.data = checked mode bs w := by
  simp only [Data.checked,checked,h.stage,h.size,h.op]

theorem wrote_eq : Data.wrote s w.data = wrote bs w.data := by
  simp only [Data.wrote,wrote,h.size]

theorem same_eq : Data.same s w.data = compared bs w.data := by
  have last : s.regs R.last = bs.length / 8 := by
    rw [←h.size]; exact (HostPacking.measure_exact.mp h.measured).2.2.2.2.2.2
  apply Bool.eq_iff_iff.mpr
  rw [Data.same_iff,compared_iff,last]
  exact forall_congr' fun i => forall_congr' fun hi => by rw [h.padded i hi]

theorem ok_eq : Data.ok s w.data = staged mode bs w := by
  rw [Data.ok,staged,h.wrote_eq,h.checked_eq,h.same_eq,h.size]

theorem actions_eq : Data.actions s w.data = dataActions mode bs w := by
  simp only [Data.actions,dataActions,h.fd,h.size,h.op,h.checked_eq]

theorem marked (post : Data.Post s w.data t es) :
    report t.mem = .fail (if wrote bs w.data then 9 else 8) := by
  have eq (i : Nat) (lo : 50005 ≤ i) (hi : i ≤ 50008) (ne : i ≠ 50007) : t.mem i = s.mem i :=
    post.frame (by omega) ne (by omega) (by omega) (by omega)
  rw [report,eq 50005 (by decide) (by decide) (by decide),eq 50006 (by decide) (by decide) (by decide),
    post.error,h.wrote_eq,eq 50008 (by decide) (by decide) (by decide)]
  exact congrArg (fun q : Report => {q with error := if wrote bs w.data then 9 else 8}) h.status

theorem ready (post : Data.Post s w.data t es) : Commit.Ready t ∧
    Commit.info t = handles mode bs w.opening := by
  have regs (i) (fixed : i = R.mode ∨ i = R.parent ∨ i = R.fd ∨ i = R.size ∨
      i = R.prior ∨ i = R.dev ∨ i = R.ino) : t.regs i = s.regs i := by
    rcases fixed with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> apply post.regs <;> decide
  have op := (regs _ (.inl rfl)).trans h.op
  refine ⟨⟨by rw [op]; exact h.lo,by rw [op]; exact h.hi,post.created⟩,?_⟩
  have prior : Commit.prior t = previous w.opening := by
    rw [←h.prior,Commit.prior,Commit.prior,regs R.prior (by simp),regs R.dev (by simp),regs R.ino (by simp)]
  rw [Commit.info,op,regs R.parent (by simp),h.parent,regs R.fd (by simp),h.fd,
    regs R.size (by simp),h.size,Clean.stageId,post.stageDev,post.stageIno,h.stage,prior]
  rfl

/-- The successful comparison goes through `close_stage`. Every earlier
failure takes `abort_stage`, with a saved identity available for cleanup. -/
theorem tail (post : Data.Post s w.data t es) : Clean.Done (Data.target s w.data) t
    (afterData mode bs w) (if staged mode bs w then
      Commit.result (handles mode bs w.opening) w.commit w.clean (.fail 9)
      else .fail (if wrote bs w.data then 9 else 8)) := by
  obtain ⟨valid,info⟩ := h.ready post
  have status := h.marked post
  simp only [Data.target,h.ok_eq,afterData,← info]
  split
  · rename_i pass
    have written := (Data.ok_iff.mp (h.ok_eq.trans pass)).1
    rw [h.wrote_eq] at written
    rw [ite_eq_left written] at status
    rw [←status]
    exact Commit.run t w.commit w.clean valid
  · have aborted := Clean.abort t w.clean valid.nofollow
    rw [Clean.known,post.created,ite_eq_right (by decide : (1 : Nat) ≠ 0),status] at aborted
    exact aborted

theorem run (startedOk : started mode w.opening = true) :
    Finished B.stage_fd s (afterOpen mode bs w) (result mode bs w) := by
  obtain ⟨t,es,steps,record,post⟩ := Data.run s w.data (h.op.symm ▸ h.lo) (h.op.symm ▸ h.hi) h.measured
  obtain ⟨u,fs,tail,rec,status,frame⟩ := finished (h.tail post)
  rw [h.actions_eq] at record
  rw [afterOpen,ite_eq_left startedOk,result,ite_eq_left startedOk]
  refine ⟨_,_,steps.trans tail,record.append rec,status,?_⟩
  intro i off
  obtain ⟨⟨slots,diag,stat,md⟩,away⟩ := late_away off
  exact (post.keeps slots (by omega) stat md away).trans (frame i off)

end Live
end FormLang.Stage2.HostedFile.Write
