import FormLang.Stage2.HostedDriverTransfer

/-!
# What reaches the destination

A checked invocation by itself does not imply a write. Only the success
branch of word 75 reaches the unique publication request. Its policy is
fixed by the source jobs, and the packet and actual service agree on the
same candidate. The rename result remains relative to the explicit OS
contract, including the fresh private name and transfer observations.
-/
namespace FormLang.Stage2.HostedDriver
open Artifact (Bytes)
open HostPath (Parts)
open HostPort (Bounded Fits)
open ProofGate (From Files)
open HostedCompile (Finished PendingAudit Transaction FileCall FileRun Invoked)
open HostedCompile.Resolve (DriverWord)
open HostedFile (ReadReplies WriteReplies)
open Entry (header Ready)

variable {j : Build} {x s t : St} {k : Transfer} {z : HostedCompile.St} {f : HostedFile.St}
  {es fs gs pre : List Event} {ev : Event} {snap : TermQuote.Snapshot} {file : Bytes}

open HostedFile.Install (OS Published)
open ProofGate (verifyAny evidence)
open ProofDriver.Budget (ports)

instance (k : Transfer) : Decidable k.Passed := by unfold Transfer.Passed; infer_instance

structure Receipt (j : Build) (k : Transfer) (pre : List Event) (ev : Event)
    (snap : TermQuote.Snapshot) (file : Bytes) : Prop where
  calls : k.calls = pre ++ [ev]
  transaction : Judged j k pre ev snap file
  command : k.publish.command = 20 ∧ k.publish.before 50000 = 3
  prepared : HostPath.prepare k.publish.before = some (j.target,file)
  size : k.reply 73 = file.length ∧ file.length ≤ 8388608
  replay : verifyAny j.files (evidence j.plan ev.before (ports j.seed j.fuel)) file = true
  unique : ∀ tr other, verifyAny j.files tr other = true → file = other
  install : ∀ {dir device}, OS dir j.target file j.wr device →
    Published k.output dir j.target j.wr device (checkedPolicy j.seed j.fuel j.files j.plan ev)
      file (publicResult dir j.target file j.wr device)

namespace HandOff
variable (h : HandOff j x k)
include h

theorem compiledBound : Bounded k.result := (h.compiled.fits h.launch.fit).mem

theorem publicationBound (yes : k.result 75 = 0) : Bounded k.reply := by
  have := h.launch.ready.target.hi
  exact (h.issue yes).bounded (publish_bounded h.compiledBound (by omega))

theorem answers : HostPort.Replies k.issued :=
  replies k.caller h.compiledBound h.publicationBound

theorem path : Run B.entry x (destination k.result k.reply) k.final k.issued :=
  h.launch.path.silentThen (normal_run _ h.launch.ready.normal _ _)

theorem compileFrame : ∀ i, DriverWord i → k.result i = header k.caller i := h.compiled.args

theorem fileFrame (yes : k.result 75 = 0) : FileFrame k.result k.reply :=
  file_frame (h.issue yes).post

theorem frame (yes : k.result 75 = 0) : ∀ i, DriverWord i → k.reply i = header k.caller i := by
  intro i cell
  have keep := h.fileFrame yes
  refine Eq.trans ?_ (h.compileFrame i cell)
  rcases cell with rfl | ⟨lo,hi⟩ | ⟨lo,hi⟩ | ⟨lo,hi⟩
  · exact keep.status
  · exact keep.table _ lo hi
  · exact keep.argv _ lo hi
  · exact keep.text _ lo hi

theorem receipt (o : Origin j) (yes : k.result 75 = 0) : ∃ pre ev snap file, Receipt j k pre ev snap file := by
  obtain ⟨pre,ev,snap,file,eq,tr⟩ := h.compiled.checked yes
  obtain ⟨_,_,_,front,post,_⟩ := tr.chain
  have output := h.launch.output h.compiled
  have prep := prepare_checked post front.source output
  obtain ⟨replay,unique⟩ := post.accepted o.verified front.source yes
  have length := (h.fileFrame yes).length.trans (post.descriptor front.source).2.1
  have cap : file.length ≤ 8388608 := by
    obtain ⟨_,hi,multiple⟩ := checked_size post front.source
    omega
  exact ⟨pre,ev,snap,file,eq,tr,⟨rfl,rfl⟩,prep,⟨length,cap⟩,replay,unique,
    fun os => install_checked post o.verified front.source yes output (h.issue yes).post os⟩

/-- File refusal and proof refusal both leave the status at its entry
value. A stale zero status cannot manufacture a successful build. -/
theorem status : k.final.mem 64 = if k.Passed then 0 else 1 := by
  have initial := h.launch.ready.status
  by_cases yes : k.result 75 = 0
  · by_cases pass : k.reply 50005 = 1
    · rw [ite_eq_left (show k.Passed from ⟨yes,pass⟩)]
      simp only [Transfer.final,finish,yes,pass,ite_true]
      exact (success_status ..).1
    rw [ite_eq_right (fun ok : k.Passed => pass ok.2)]
    simp only [Transfer.final,finish,yes,pass,ite_true,ite_false]
    exact (h.frame yes _ (.inl rfl)).trans initial
  rw [ite_eq_right (fun ok : k.Passed => yes ok.1)]
  simp only [Transfer.final,finish,yes,ite_false]
  exact (h.compileFrame _ (.inl rfl)).trans initial

theorem refused (bad : ¬k.Passed) :
    (34 ≤ k.final.regs R.err ∧ k.final.regs R.err ≤ 63) ∨ k.final.regs R.err = 99 := by
  by_cases yes : k.result 75 = 0
  · have miss : k.reply 50005 ≠ 1 := fun pass => bad ⟨yes,pass⟩
    simp only [Transfer.final,finish,yes,miss,ite_true,ite_false]
    exact .inl ⟨show 34 ≤ 63 by decide,Nat.le_refl _⟩
  simp only [Transfer.final,finish,yes,ite_false]
  change (34 ≤ k.result 75 ∧ k.result 75 ≤ 63) ∨ k.result 75 = 99
  have : (34 ≤ k.result 75 ∧ k.result 75 ≤ 61) ∨ k.result 75 = 99 := h.compiled.error yes
  omega

end HandOff

end FormLang.Stage2.HostedDriver
