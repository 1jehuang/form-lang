import FormLang.Stage2.LinuxStartResult
import FormLang.Stage2.NativeLiveCold
import FormLang.Stage2.ProofVectorBoot

/-!
# Reading the destination of a real normal command

A submit is weaker than a commit. For each actual submit the model of
pinned local storage decides the destination from the raw file packets.
It is quantified *after* compilation so there is no premise of a known
file, a successful reference check, an open descriptor or a rename. A
fresh consumer uses those exact bytes, not a second candidate.
-/
namespace FormLang.Stage2.LinuxStart
open Artifact (Bytes)
open LinuxExec (State returnIP)
open HostPort (Window Stack Deep view Event)
open HostPort.Nested (Isolated)
open HostedDriver (Build Origin Transfer St Conclusion HandOff Blame Motion service implementation depth)

variable {j : Build} {w : Window} {prog : Bytes} {x y z a b final : State}
  {t : St} {k : Transfer} {pc : Nat} {logs : List Event} {d : Deep w 256}

open HostedDriver (Receipt Judged)
open HostedCompile (Transaction)
open ProofGate (Claims Walk CheckedHeap FirstFault evidence)
open ProofDriver.Budget (ports)
variable {pre : List Event} {ev : Event} {file : Bytes} {snap : TermQuote.Snapshot}
universe v

open HostedDriver (publicResult checkedPolicy)
open HostedFile.Install (OS Published)
open ProofGate (receiptAny verifyAny)
open ProofInbox (regular)

abbrev transcript (j : Build) (ev : Event) := evidence j.plan ev.before (ports j.seed j.fuel)

open Simd.VectorMixed (ScalarRAM unpack)

/-- In both cases consume the submitted ELF from reset, using the same ABI
transcript and every record including unexecuted code. The scalar proof
covers live fetch and data walks. The vector projection uses static mapped
RAM, and classifies failed setup as well as execution. No safety or
termination of arbitrary payload programs is implied. -/
def Cold (j : Build) (ev : Event) (file : Bytes) : Prop :=
  (∃ cs ast xs, ProofGate.Verified j.files (transcript j ev) file j.plan cs ast xs ∧
    NativeBootstrap.Application ast file ∧ NativeTrapRun.Runnable ast file ∧
    NativeLive.Consumer ast file ∧ ProofGate.AffineClaims j.plan ast xs (transcript j ev) file ∧
    (j.plan.source.language = 2 → ∃ q, NamedControl.Admitted j.plan.source.program q ∧
      cs = NamedScalar.sysA q.code ∧ ast = .asm q.code ∧ ProofGate.NamedApplication q file)) ∨
  (∃ p m rows packet image body,
    ProofVector.Verified j.files (transcript j ev) file j.plan p m rows packet image body ∧
    Simd.VectorMixed.Correct p.image image (file.drop 0x5000) ∧
    ∀ d, ∃ t, ProofVector.Boot.Launch p image file d t ∧
      ∀ env, ScalarRAM (unpack 8 image) 0 d.source → ProofVector.Boot.Behavior p image file d t env)

theorem cold (o : Origin j) (checked : verifyAny j.files (transcript j ev) file = true) :
    Cold j ev file := by
  rcases ProofGate.verifyAny_iff.mp checked with scalar | vector
  · obtain ⟨q,cs,ast,xs,_,_,_,_,_,_,ok,_,_,_,_,_,app,run,_⟩ :=
      ProofGate.verify_live scalar 0 NativeTrapRun.reliable
    cases o.source.unique ok.source
    refine .inl ⟨cs,ast,xs,ok,app,run,run.live_data,?_,?_⟩
    · rw [← ok.exact]
      exact ok.passed.affine_claims ok.lower
    intro lang
    obtain ⟨q,named,text⟩ := ok.input.named_source lang
    have parsed := ok.parsed
    rw [text,NamedScalar.parse_sysA] at parsed
    cases Option.some.inj parsed
    exact ⟨q,named,text,rfl,ProofGate.named_correct named app run⟩
  obtain ⟨q,p,m,rows,packet,image,body,ok,boot⟩ := ProofVector.verify_boot vector
  cases o.source.unique ok.source.source
  refine .inr ⟨p,m,rows,packet,image,body,ok,ok.correct,?_⟩
  intro d
  obtain ⟨_,launch⟩ := boot d
  exact ⟨_,launch,launch.consume⟩

/-- The gate is tied to the final occurrence of command 21; the proof
result, mandatory jobs and heap are not supplied to the process. -/
structure Submission (j : Build) (k : Transfer) (pre : List Event) (ev : Event)
    (snap : TermQuote.Snapshot) (file : Bytes) : Prop where
  receipt : Receipt j k pre ev snap file
  proof : Decided j k pre ev snap file
  checked : k.result 75 = 0
  jobs : Walk j.plan ev.before (ports j.seed j.fuel)
  claims : Claims.{v} true j.files j.plan snap (transcript j ev)
  heap : CheckedHeap.{v} j.plan snap ev.before (ports j.seed j.fuel)
  mounted : receiptAny j.seed (regular j.world) j.input.path (transcript j ev) file = true
  cold : Cold j ev file

theorem Command.submit (run : Command j w prog x final k logs) (o : Origin j) (yes : k.result 75 = 0) :
    ∃ pre ev snap file, Submission.{v} j k pre ev snap file := by
  obtain ⟨pre,ev,snap,file,r,c,pass⟩ := run.submitted o yes
  obtain ⟨jobs,claims,heap⟩ := (c.decision.{v} o).1.mp yes
  have same := ProofInbox.load_regular o.mount.honest.read.stable o.loaded
  exact ⟨pre,ev,snap,file,r,c,yes,jobs,claims,heap,
    ProofGate.checksAny.mpr ⟨o.verified,j.files,same,r.replay⟩,cold o r.replay⟩

namespace Submission
variable (sub : Submission.{v} j k pre ev snap file)
include sub

theorem unique {seed other : Bytes} {tr} (claim : receiptAny seed (regular j.world) j.input.path tr other = true) :
    seed = j.seed ∧ other = file := ProofGate.receiptAny_unique claim sub.mounted

/-- Replacing an unread path is allowed. The transitive import closure,
including every consulted existing name, fixes the actual checked snapshot. -/
theorem substitutions (o : Origin j) {next : ProofInbox.Directory}
    (same : ProofInbox.Agrees j.world next j.input.path) (seed : Bytes) (tr : ProofGate.Transcript)
    (other : Bytes) : receiptAny seed (regular next) j.input.path tr other = true ↔
      j.seed = seed ∧ ProofGate.Passed true j.plan snap tr ∧ file = other := by
  obtain ⟨_,_,_,_,post,_⟩ := sub.receipt.transaction.chain
  have fixed : LinuxSeed.verify seed = true ↔ j.seed = seed := by
    constructor
    · intro ok
      exact Option.some.inj ((beq_iff_eq.mp o.verified).symm.trans (beq_iff_eq.mp ok))
    · rintro rfl; exact o.verified
  rw [receiptAny,ProofInbox.load_regular_of_agrees o.mount.honest.read.stable o.loaded same,
    Option.any_some,Bool.and_eq_true,fixed,post.receipt]

/-- Public state after this particular attempt. Old bytes or absence
survive *any* returning publication failure, including a failed rename. -/
theorem projection (run : Command j w prog x final k logs) {dir device}
    (os : OS dir j.target file j.wr device) :
    let result := publicResult dir j.target file j.wr device
    (result.1 = true ↔ (final.reg .rdi).toNat = 0) ∧
    result.2 (HostPath.key j.target.name) =
      (if (final.reg .rdi).toNat = 0 then some file else dir (HostPath.key j.target.name)) ∧
    (∀ name, name ≠ HostPath.key j.target.name →
      name ≠ HostPath.key (HostedFile.Write.stage j.target j.wr.opening) → result.2 name = dir name) ∧
    ((final.reg .rdi).toNat = 0 → device.contents = file) := by
  have effect := sub.receipt.install os
  have pass : (final.reg .rdi).toNat = 0 ↔ k.reply 50005 = 1 := by
    rw [run.success,and_iff_right sub.checked]
  exact ⟨effect.success.trans pass.symm,by simpa only [pass] using effect.entry,effect.frame,
    fun yes => (effect.contents (pass.mp yes)).2.2⟩

theorem consume (run : Command j w prog x final k logs) {dir device} (os : OS dir j.target file j.wr device)
    (exit : (final.reg .rdi).toNat = 0) {bytes : Bytes}
    (lookup : (publicResult dir j.target file j.wr device).2 (HostPath.key j.target.name) = some bytes) :
    bytes = file ∧ device.contents = bytes ∧ Cold j ev bytes ∧
      receiptAny j.seed (regular j.world) j.input.path (transcript j ev) bytes = true := by
  obtain ⟨_,entry,_,contents⟩ := sub.projection run os
  rw [ite_eq_left exit] at entry
  cases Option.some.inj (lookup.symm.trans entry)
  exact ⟨rfl,contents exit,sub.cold,sub.mounted⟩

end Submission

end FormLang.Stage2.LinuxStart
