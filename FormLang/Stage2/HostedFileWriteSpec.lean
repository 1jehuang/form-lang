import FormLang.Stage2.HostedFileOpenSpec
import FormLang.Stage2.HostedFileCommitSpec

/-!
# Packet-only acceptance of a prepared file publication

No guest states or existentially chosen event lists occur in `Admit`. The
word comparison includes the padding word even when the file is empty or
aligned. A `Reply` describes the whole private post-call buffer, so a
reported full byte count alone does not imply that comparison succeeds.
-/
namespace FormLang.Stage2.HostedFile.Write
open Artifact (Bytes)
open NativeFileProtocol (Identity)

def previous (o : OpenReplies) : Option Identity :=
  if o.prior.regular then some o.prior.fields.id else none

def handles (mode : Nat) (bs : Bytes) (o : OpenReplies) : Commit.Info :=
  ⟨mode,o.directory.rc,o.create.rc,bs.length,o.initial.fields.id,previous o⟩

def named (mode : Nat) (o : OpenReplies) : Bool :=
  decide (o.directory.rc ≤ 2147483647 ∧ Open.proceed mode o.prior = true)

def opened (mode : Nat) (o : OpenReplies) : Bool :=
  named mode o && decide (o.random.rc = 16 ∧ o.create.rc ≤ 2147483647)

def started (mode : Nat) (o : OpenReplies) : Bool := opened mode o && o.initial.regular

def wrote (bs : Bytes) (d : DataReplies) : Bool :=
  decide (d.write.rc = bs.length ∧ d.chmod.rc = 0 ∧ d.sync.rc = 0)

def checked (mode : Nat) (bs : Bytes) (w : WriteReplies) : Bool :=
  decide (w.data.after.regular = true ∧ w.data.after.fields.id = w.opening.initial.fields.id ∧
    w.data.after.fields.size = bs.length ∧ w.data.after.fields.mode = (writeMode mode).expected)

def compared (bs : Bytes) (d : DataReplies) : Bool :=
  (List.range (bs.length / 8 + 1)).all fun i =>
    HostPacking.paddedWord bs i == d.pread.words (12000000+i)

def staged (mode : Nat) (bs : Bytes) (w : WriteReplies) : Bool :=
  wrote bs w.data && checked mode bs w && (w.data.pread.rc == bs.length) && compared bs w.data

def Admit (mode : Nat) (bs : Bytes) (w : WriteReplies) : Prop :=
  started mode w.opening = true ∧ staged mode bs w = true ∧
    Commit.ok (handles mode bs w.opening) w.commit w.clean = true

theorem started_iff (mode : Nat) (o : OpenReplies) :
    started mode o = true ↔ o.directory.rc ≤ 2147483647 ∧ Open.proceed mode o.prior = true ∧
      o.random.rc = 16 ∧ o.create.rc ≤ 2147483647 ∧ o.initial.regular = true := by
  simp only [started,opened,named,Bool.and_eq_true,decide_eq_true_eq,and_assoc]

theorem compared_iff (bs : Bytes) (d : DataReplies) :
    compared bs d = true ↔ ∀ i ≤ bs.length/8, HostPacking.paddedWord bs i = d.pread.words (12000000+i) := by
  simp only [compared,List.all_eq_true,List.mem_range,Nat.lt_succ_iff,beq_iff_eq]

theorem staged_iff (mode : Nat) (bs : Bytes) (w : WriteReplies) :
    staged mode bs w = true ↔ w.data.write.rc = bs.length ∧ w.data.chmod.rc = 0 ∧
      w.data.sync.rc = 0 ∧ w.data.after.regular = true ∧
      w.data.after.fields.id = w.opening.initial.fields.id ∧ w.data.after.fields.size = bs.length ∧
      w.data.after.fields.mode = (writeMode mode).expected ∧ w.data.pread.rc = bs.length ∧
      ∀ i ≤ bs.length/8, HostPacking.paddedWord bs i = w.data.pread.words (12000000+i) := by
  simp only [staged,wrote,checked,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq,compared_iff,and_assoc]

theorem admit_iff (mode : Nat) (bs : Bytes) (w : WriteReplies) :
    Admit mode bs w ↔ w.opening.directory.rc ≤ 2147483647 ∧ Open.proceed mode w.opening.prior = true ∧
      w.opening.random.rc = 16 ∧ w.opening.create.rc ≤ 2147483647 ∧ w.opening.initial.regular = true ∧
      w.data.write.rc = bs.length ∧ w.data.chmod.rc = 0 ∧ w.data.sync.rc = 0 ∧
      w.data.after.regular = true ∧ w.data.after.fields.id = w.opening.initial.fields.id ∧
      w.data.after.fields.size = bs.length ∧ w.data.after.fields.mode = (writeMode mode).expected ∧
      w.data.pread.rc = bs.length ∧
      (∀ i ≤ bs.length/8, HostPacking.paddedWord bs i = w.data.pread.words (12000000+i)) ∧
      w.clean.close.rc = 0 ∧ w.commit.sibling.regular = true ∧
      w.commit.sibling.fields.id = w.opening.initial.fields.id ∧
      LinuxMetadata.lookup w.commit.target.rc w.commit.target.fields = some (previous w.opening) ∧
      w.commit.rename.rc = 0 := by
  simp only [Admit,started_iff,staged_iff,Commit.ok_iff,handles,and_assoc]

end FormLang.Stage2.HostedFile.Write
