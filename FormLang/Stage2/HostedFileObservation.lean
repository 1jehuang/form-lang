import FormLang.Stage2.HostedFileWriteSpec
import FormLang.Stage2.HostedFileDataPadding

/-!
# External observations of a regular-file publication

The OS supplies counts, possible errors and the independently observed
contents of the new inode. The remaining `HostFile.Write` fields below
come from packets. In particular there is no equality assumption between
these contents and the source. The copy contract concerns a private
post-kernel window: partial writes preserve its untouched bytes, including
the cleared endpoint. It is not a guarantee about the physical syscall.
-/
namespace FormLang.Stage2.HostedFile.Install
open Artifact (Bytes)
open LinuxFile (returned)
open HostedFile.Write (previous checked wrote staged compared handles)

structure Device where
  written : Nat
  contents : Bytes
  limit : Nat
  writeError : Option (Fin 4095)
  readError : Option (Fin 4095)
  cleanup : Bool

def Device.probe (f : Device) (n : Nat) : Bytes := f.contents.take (min n f.limit)

/-- A failed target stat must not masquerade as confirmed absence. The
private cleanup projection is not used for the public destination. -/
def observe (w : WriteReplies) (f : Device) : HostFile.Write :=
  let target := LinuxMetadata.lookup w.commit.target.rc w.commit.target.fields
  { stage := {
      prior := previous w.opening
      created := w.opening.initial.fields.id
      written := f.written
      contents := f.contents
      readLimit := f.limit
      siblingAfter := if w.commit.sibling.regular then some w.commit.sibling.fields.id else none
      targetAfter := target.join }
    descriptorAfter := w.data.after.fields.id
    chmodOK := w.data.chmod.rc == 0
    modeAfter := if w.data.after.regular then w.data.after.fields.mode else 0
    syncOK := w.data.sync.rc == 0
    closed := w.clean.close.rc == 0
    renameOK := target.isSome && w.commit.rename.rc == 0
    cleanupOK := f.cleanup }

/-- The external byte copy is required only if the actual caller reaches
`pread64`. `scratch` may be dirty except for the one preserved endpoint.
No equality with the write window or comparison result is prescribed. -/
structure Pread (size : Nat) (r : Reply) (f : Device) : Prop where
  count : r.rc = returned f.readError (f.probe size).length
  copy : f.readError = none → ∃ scratch : Mem, scratch (12000000 + size/8) = 0 ∧
    ∀ i ≤ size/8, r.words (12000000+i) = putBytes scratch 12000000 (f.probe size) (12000000+i)

structure Transfers (size : Nat) (w : WriteReplies) (f : Device) : Prop where
  write : w.data.write.rc = returned f.writeError f.written
  sizeAfter : w.data.write.rc = size → w.data.chmod.rc = 0 → w.data.sync.rc = 0 →
    w.data.after.regular = true → f.contents.length = w.data.after.fields.size
  read : w.data.write.rc = size → w.data.chmod.rc = 0 → w.data.sync.rc = 0 →
    w.data.after.regular = true → w.data.after.fields.id = w.opening.initial.fields.id →
    w.data.after.fields.size = size → w.data.after.fields.mode = 33152 → Pread size w.data.pread f

variable {bs : Bytes} {f : Device} {w : WriteReplies} {d : DataReplies}

private theorem compare_iff (h : Pread bs.length d.pread f) (none : f.readError = none)
    (full : (f.probe bs.length).length = bs.length) :
    compared bs d = true ↔ HostPacking.compare bs (f.probe bs.length) = true := by
  obtain ⟨scratch,zero,copy⟩ := h.copy none
  rw [Write.compared_iff,HostPacking.compare,HostPacking.compareThrough_exact]
  apply forall_congr'; intro i
  apply forall_congr'; intro hi
  rw [copy _ hi,Data.putBytes_padded (by rw [full]; exact zero) _ (by rw [full]; exact hi)]

private theorem read_iff (cap : bs.length ≤ 8388608) (h : Pread bs.length d.pread f) :
    d.pread.rc = bs.length ∧ compared bs d = true ↔ f.readError = none ∧
      (f.probe bs.length).length = bs.length ∧ HostPacking.compare bs (f.probe bs.length) = true := by
  rw [h.count,LinuxFile.returned_exact cap,and_assoc]
  exact and_congr_right fun none => and_congr_right fun full => compare_iff h none full

private theorem write_iff (cap : bs.length ≤ 8388608) (h : Transfers bs.length w f) :
    wrote bs w.data = true ↔ f.writeError = none ∧ (observe w f).stage.written = bs.length ∧
      (observe w f).chmodOK = true ∧ (observe w f).syncOK = true := by
  rw [wrote,decide_eq_true_eq,h.write,LinuxFile.returned_exact cap]
  simp only [observe,beq_iff_eq,and_assoc]

private theorem checked_iff (h : Transfers bs.length w f) (ok : wrote bs w.data = true) :
    checked 3 bs w = true ↔ (observe w f).descriptorAfter = (observe w f).stage.created ∧
      (observe w f).stage.contents.length = bs.length ∧
      (observe w f).modeAfter = HostFile.Mode.regular.expected := by
  obtain ⟨written,mode,sync⟩ := of_decide_eq_true ok
  by_cases regular : w.data.after.regular = true
  · simp only [checked,decide_eq_true_eq,observe,regular,true_and,ite_true,
      h.sizeAfter written mode sync regular]; rfl
  · simp only [checked,decide_eq_true_eq,observe,regular]
    simp [HostFile.Mode.expected]

private theorem read (h : Transfers bs.length w f) (written : wrote bs w.data = true)
    (ok : checked 3 bs w = true) : Pread bs.length w.data.pread f := by
  obtain ⟨wr,mode,sync⟩ := of_decide_eq_true written
  obtain ⟨regular,id,size,perm⟩ := of_decide_eq_true ok
  exact h.read wr mode sync regular id size perm

private def DataOK (bs : Bytes) (o : HostFile.Write) : Prop :=
  o.stage.written = bs.length ∧ o.chmodOK ∧ o.syncOK ∧
    o.descriptorAfter = o.stage.created ∧ o.stage.contents.length = bs.length ∧
    o.modeAfter = HostFile.Mode.regular.expected ∧
    (LinuxFile.readback o bs.length).length = bs.length ∧
    HostPacking.compare bs (LinuxFile.readback o bs.length)

private def EntriesOK (o : HostFile.Write) : Prop :=
  o.closed ∧ o.stage.siblingAfter = some o.stage.created ∧
    o.stage.targetAfter = o.stage.prior ∧ o.renameOK

private theorem data_iff (cap : bs.length ≤ 8388608) (h : Transfers bs.length w f) :
    staged 3 bs w = true ↔ f.writeError = none ∧ f.readError = none ∧ DataOK bs (observe w f) := by
  simp only [staged,Bool.and_eq_true,beq_iff_eq,and_assoc]
  constructor
  · rintro ⟨written,check,probe⟩
    obtain ⟨we,count,mode,sync⟩ := (write_iff cap h).mp written
    obtain ⟨id,size,perm⟩ := (checked_iff h written).mp check
    obtain ⟨pe,len,same⟩ := (read_iff cap (read h written check)).mp probe
    exact ⟨we,pe,count,mode,sync,id,size,perm,len,same⟩
  · rintro ⟨we,pe,count,mode,sync,id,size,perm,len,same⟩
    have written := (write_iff cap h).mpr ⟨we,count,mode,sync⟩
    have check := (checked_iff h written).mpr ⟨id,size,perm⟩
    exact ⟨written,check,(read_iff cap (read h written check)).mpr ⟨pe,len,same⟩⟩

private theorem entries_iff (bs : Bytes) (w : WriteReplies) (f : Device) :
    Commit.ok (handles 3 bs w.opening) w.commit w.clean = true ↔ EntriesOK (observe w f) := by
  rw [Commit.ok_iff]
  simp only [handles,EntriesOK,observe,Bool.and_eq_true,beq_iff_eq]
  cases LinuxMetadata.lookup w.commit.target.rc w.commit.target.fields <;>
    cases w.commit.sibling.regular <;> simp

/-- Exactly the independent `HostFile` acceptance test, with explicit
Linux errno rejection. Neither host-file equality nor a returned success
flag is a premise of this equivalence. -/
theorem transport_iff (cap : bs.length ≤ 8388608) (h : Transfers bs.length w f) :
    staged 3 bs w = true ∧ Commit.ok (handles 3 bs w.opening) w.commit w.clean = true ↔
      f.writeError = none ∧ f.readError = none ∧ HostFile.verify bs (observe w f) .regular ∧
        (observe w f).renameOK := by
  rw [data_iff cap h,entries_iff _ _ f]
  simp only [DataOK,EntriesOK,HostFile.verify,LinuxFile.readback,Bool.and_eq_true,beq_iff_eq,and_assoc]

end FormLang.Stage2.HostedFile.Install
