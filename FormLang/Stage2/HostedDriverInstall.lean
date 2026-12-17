import FormLang.Stage2.HostedCompileDecision
import FormLang.Stage2.HostedDriverRequest
import FormLang.Stage2.HostedFileInstall

/-!
# Normal ELF publication from the live compiler reply

Preparing the request only needs the descriptor, not a successful verdict.
The caller must still branch on word 75 before issuing this command. The
public projection below uses that verdict to prove the independent replay
check for the very same bytes. It assumes the pinned-directory and atomic
rename model of `HostFile.publish`, not a native syscall or cleanup proof.
-/
namespace FormLang.Stage2.HostedDriver
open Artifact (Bytes)
open HostPath (Parts key)
open HostFile (Directory)
open HostedCompile (Checked)
open HostedFile (ReadReplies WriteReplies)
open ProofGate (Files From)
open ProofSource (Plan)
open TermQuote (Snapshot)

variable {seed file : Bytes} {fuel out : Nat} {files : Files} {p : Plan} {snap : Snapshot}
  {s z : HostedCompile.St} {es evs : List Event} {e : Event} {a : Parts}
  {rd : ReadReplies} {wr : WriteReplies} {t : HostedFile.St}

/-- The guarded end pointer and actual byte count rule out clipping a
partial final word or running past either service's data window. -/
theorem checked_size (h : Checked seed fuel files p s z es e snap file) (src : From true files p) :
    5120 < file.length / 4 ∧ file.length / 4 ≤ 246784 ∧
    file.length = 4 * (file.length / 4) := by
  obtain ⟨_,_,j⟩ := h.chain
  rw [← (h.descriptor src).2.1,j.candidate.2.1,HostedCompile.Candidate.elf_length,
    Nat.mul_div_cancel_left _ (by decide : 0 < 4)]
  exact ⟨j.valid.size.1,j.valid.size.2,rfl⟩

private theorem publish_cells (m : Mem) (out base n : Nat) (lo : 100000 ≤ base) :
    HostPath.cells (publishRequest m out) base n = HostPath.cells m base n :=
  HostedFile.cells_eq fun _ _ => publish_frame _ _ _ (by omega) (by omega)

/-- The ABI stores preserve both the path through its terminator and the
argument words of the live ELF. The two spans need not be disjoint. -/
theorem prepare_checked (h : Checked seed fuel files p s z es e snap file) (src : From true files p)
    (path : HostPath.Valid z.mem out 3 a) :
    HostPath.prepare (publishRequest z.mem out) = some (a,file) := by
  obtain ⟨base,len,width,packed,_⟩ := h.descriptor src
  obtain ⟨_,cap,aligned⟩ := checked_size h src
  obtain ⟨mode,target,data,size,bytes,_⟩ := publish_header z.mem out
  apply HostPath.prepare_exact.mpr
  refine ⟨?_,by rw [mode]; decide,?_,?_⟩
  · rw [HostPath.Header,mode,size,len,bytes,width]
    exact ⟨by decide,by decide,by omega,by decide⟩
  · rw [target,mode]
    refine ⟨?_,path.window,path.separated,path.legal⟩
    rw [HostPath.through_exact,publish_cells _ _ _ _ path.window.1]
    exact HostPath.through_exact.mp path.words
  · rw [HostPath.Payload,data,base,size,len,bytes,width]
    refine ⟨file.length / 4,by decide,by decide,by omega,aligned,?_⟩
    rw [publish_cells _ _ _ _ (by decide)]
    rw [base,len,width] at packed
    exact (HostPacking.pack_exact.mp packed).2

/-- The file invocation, including the caller's request stores, does not
set the driver exit status or disturb the inputs to either reporting path. -/
structure FileFrame (before after : Mem) : Prop where
  status : after 64 = before 64
  length : after 73 = before 73
  argv : ∀ i, 100000 ≤ i → i < 200000 → after i = before i
  table : ∀ i, 1000 ≤ i → i < 4000 → after i = before i
  text : ∀ i, 300000 ≤ i → i < 332768 → after i = before i

theorem file_frame {m : Mem} (post : HostedFile.Post (publishRequest m out) rd wr t evs) :
    FileFrame m t.mem := by
  have write : 2 < publishRequest m out 50000 := by rw [(publish_header m out).1]; decide
  have low (i : Nat) (hi : i < 9980) : t.mem i = m i := by
    have caller : HostedFile.Caller i := by constructor <;> omega
    exact (post.frame i caller (.inl write)).trans (publish_frame _ _ i (by omega) (by omega))
  have high (i : Nat) (lo : 100000 ≤ i) (hi : i < 10000000) : t.mem i = m i :=
    (post.frame i (HostedFile.caller lo hi) (.inl write)).trans
      (publish_frame _ _ i (by omega) (by omega))
  exact ⟨low 64 (by decide),low 73 (by decide),fun i lo hi => high i lo (by omega),
    fun i _ hi => low i (by omega),fun i lo hi => high i (by omega) (by omega)⟩

/-- No success or packet constraints beyond the reply types. In particular
an opening failure still returns a checked path and the driver frame. -/
theorem run_checked (h : Checked seed fuel files p s z es e snap file) (src : From true files p)
    (path : HostPath.Valid z.mem out 3 a) (bounded : HostPort.Bounded z.mem)
    (rd : ReadReplies) (wr : WriteReplies) :
    ∃ t evs, HostedFile.Run HostedFile.B.entry ⟨fun _ => 0,publishRequest z.mem out⟩
      HostedFile.B.halt t evs ∧ HostedFile.Post (publishRequest z.mem out) rd wr t evs ∧
      HostPath.prepare (publishRequest z.mem out) = some (a,file) ∧ FileFrame z.mem t.mem := by
  have small : out < 2^64 := by have := path.window.2.2; omega
  obtain ⟨t,evs,run,post⟩ := HostedFile.run ⟨fun _ => 0,publishRequest z.mem out⟩
    ⟨fun _ => show 0 < 2^64 by decide,publish_bounded bounded small⟩ rd wr
  exact ⟨t,evs,run,post,prepare_checked h src path,file_frame post⟩

open HostedFile.Install

/-- Only the independent check and reference fields are policy. `request`
supplies the name, suffix and I/O observation from the actual packets. -/
def checkedPolicy (seed : Bytes) (fuel : Nat) (files : Files) (p : Plan) (e : Event) :
    HostFile.Request :=
  ⟨[],[],ProofGate.verifyAny files (ProofGate.evidence p e.before (ProofDriver.Budget.ports seed fuel)),
    .omitted,none⟩

/-- The host publication model operates directly on the live file, not a
second candidate reconstructed from an unrelated bootstrap memory. -/
def publicResult (d : Directory) (a : Parts) (file : Bytes) (wr : WriteReplies) (f : Device) :
    Bool × Directory :=
  HostFile.publish d (key a.name)
    (key (HostPath.hex (HostedFile.bytes wr.opening.random.words 55000 16)))
    .regular file (projection wr f)

/-- Under the file service's existing OS contract, the actual report bit
decides the public rename. Failure preserves the old target. The private
sibling is deliberately excluded from the unrelated-name guarantee. -/
theorem install_checked {d : Directory} {f : Device} (h : Checked seed fuel files p s z es e snap file)
    (ok : LinuxSeed.verify seed = true) (src : From true files p) (yes : z.mem 75 = 0)
    (path : HostPath.Valid z.mem out 3 a)
    (post : HostedFile.Post (publishRequest z.mem out) rd wr t evs) (os : OS d a file wr f) :
    Published t d a wr f (checkedPolicy seed fuel files p e) file (publicResult d a file wr f) := by
  let policy := checkedPolicy seed fuel files p e
  let r := request a wr f policy
  have check : policy.check file = true := (h.accepted ok src yes).1
  have prep := prepare_checked h src path
  have cap : file.length ≤ 8388608 := by
    have valid := HostPath.prepare_exact.mp prep
    rw [valid.length]
    exact valid.header.2.2.1
  have pass : t.mem 50005 = 1 ↔ HostFile.Accepted d r file := by
    rw [post.write_pass prep,(publish_header z.mem out).1]
    exact (accept_iff cap check rfl os).symm
  obtain ⟨ready,target⟩ := HostFile.publish_exact d r.name r.suffix .regular file r.io
  have success : (publicResult d a file wr f).1 = true ↔ t.mem 50005 = 1 := by
    rw [pass]
    exact ready.trans ⟨fun reached => ⟨check,rfl,reached⟩,fun acc => acc.2.2⟩
  refine ⟨pass,success,?_,?_,fun hit => exact_contents (pass.mp hit),?_⟩
  · simp only [← success]
    exact target
  · intro k other tmp
    have off : k ≠ HostFile.sibling r.name r.suffix := by
      rw [show HostFile.sibling r.name r.suffix = _ from sibling a wr f policy]
      exact tmp
    exact HostFile.publish_frame other off
  · intro _ supplied
    cases supplied

end FormLang.Stage2.HostedDriver
