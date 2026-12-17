import FormLang.Stage2.ProofVectorLaunch
import FormLang.Stage2.ProofVectorCopy
import FormLang.Stage2.ProofInstalled
import FormLang.Stage2.ProofNativeGate

/-! Audited named SIMD dispatch from the actual observed file closure.
The normal publication policy here is the driver bit and client checks,
not an extra comparison against an independent recompilation. Its equivalence
to source replay is a conclusion, including the patched bytes checked by
the proof jobs. The caller's snapshots and copies are counted operations.
-/
namespace FormLang.Stage2.ProofGate.Vector
open Artifact (Bytes)
open ProofDriver (RAM Trace Monitored Invoked verdict)
open ProofSource (Plan)
open LinuxExec (State)
open SimdGuest.Host (Window)
open NamedVector (Program)
open Scalar (Host Argument)
open ProofVector (upper lowerRAM copy quote start Copied Both)
open Simd.Relocation (patched)
open HostPath (Parts)

universe u

/-- Witnesses produced as a unit. In particular, the file is not selected
by an output service response and the two reservations do not get to
choose separate source texts. -/
structure Batch where
  files : Files
  plan : Plan
  program : Program
  reserved : State
  cold : RAM
  rows : List (List Nat)
  packet : Bytes
  image : Bytes
  body : Bytes
  file : Bytes
  simd : State
  jobs : RAM

abbrev Batch.mem (d : Batch) (v : Window) := upper v (copy v d.simd)
abbrev Batch.snapshot (d : Batch) (v : Window) := quote d.plan v (copy v d.simd)
abbrev Batch.allow (d : Batch) (b : Host) := permit d.jobs b.io b.req d.file
abbrev Batch.receipt (d : Batch) (b : Host) := evidence d.plan d.jobs b.io

structure Origin (b : Host) (v : Window) (d : Batch) : Prop where
  input : Read b d.files
  source : ProofVector.Source d.files d.plan d.program
  both : Both b.seed v.toWindow b.initial d.reserved b.hw b.counter d.program d.cold d.rows
    d.packet d.image d.body d.file
  copied : Copied b.seed v b.initial d.reserved d.simd d.program d.cold d.rows d.file
  prepared : Prepared d.plan (d.snapshot v) b.dirty d.jobs

variable {b : Host} {v : Window} {d : Batch} {t : Trace} {files : Files} {q : Plan} {p : Program}
  {ws cs : List Nat} {after : Bool × HostPath.Files}

theorem Origin.selected (o : Origin b v d) :
    attempt b = some (d.files,d.program.records,d.program.text) ∧
    Blocked b.seed b.reads :=
  ⟨launch_iff.mpr ⟨o.input.verified,o.input.loaded,_,_,o.source,rfl,rfl⟩,
    blocked (exclusive o.source o.input.loaded)⟩

/-- Compare any transcript and file with what reached the proof call. -/
theorem Origin.receipt_iff (o : Origin b v d) {tr : Transcript} {file : Bytes} :
    receiptAny b.seed (ProofInbox.regular b.world) b.reads.path tr file = true ↔
      Passed true d.plan (d.snapshot v) tr ∧ d.file = file := by
  rw [o.input.receipt o.source,o.both.verify_iff o.source o.copied]

/-- Mappings extend the scalar window. Dynamic safety is needed at the
actual staged slot-37 input only. No proof or target service is needed. -/
structure Boot (b : Host) (v : Window) : Prop where
  mounted : Mounted b.seed b.reads b.target.store b.root
  mapping : v.toWindow = b.window
  entry : LinuxExec.Entry b.window b.initial
  hardware : NativeTrapRun.Reliable b.hw
  safe : ∀ ⦃fs q p⦄, Read b fs → ProofVector.Source fs q p → ∀ ⦃y m rs i a body file⦄,
    Both b.seed v.toWindow b.initial y b.hw b.counter p m rs i a body file →
      SimdGuest.Safe v (start v b.initial y p)

theorem Boot.begin (setup : Boot b v) (selection : attempt b = some (files,ws,cs)) :
    ∃ d, Origin b v d ∧ d.files = files ∧ d.program.records = ws ∧ d.program.text = cs := by
  obtain ⟨ok,got,q,p,src,rfl,rfl⟩ := launch_iff.mp selection
  have input := read setup.mounted got
  have entry : LinuxExec.Entry v.toWindow b.initial := setup.mapping.symm ▸ setup.entry
  obtain ⟨y,m,rows,i,a,body,file,both⟩ := src.both ok entry b.counter setup.hardware
  obtain ⟨z,c⟩ := both.copied src ok (setup.safe input src both)
  obtain ⟨h,ready⟩ := both.prepared src c b.dirty
  exact ⟨⟨files,q,p,y,m,rows,i,a,body,file,z,h⟩,⟨input,src,both,c,ready⟩,rfl,rfl,rfl⟩

/-- The target contract applies only on publication. -/
structure Setup (b : Host) (v : Window) : Prop extends Boot b v where
  target : ∀ ⦃d⦄, Origin b v d → d.allow b = true → b.target.Ready b.seed (d.mem v) d.file

structure Jobs (b : Host) (v : Window) (d : Batch) (t : Trace) : Prop where
  origin : Origin b v d
  calls : Monitored b.seed d.jobs b.io t
  decision : Decision.{u} d.files d.plan (d.snapshot v) d.jobs b.io

theorem Jobs.gate (j : Jobs.{u} b v d t) : d.allow b = true ↔
    verdict d.jobs b.io = 1 ∧ Allowed b.seed b.world b.reads.path (d.receipt b) b.req d.file := by
  rw [Batch.allow,permit_iff,Allowed,j.origin.receipt_iff]
  exact ⟨fun ⟨yes,policy⟩ => ⟨yes,⟨((j.decision.passed.mp yes).2.1).checked,rfl⟩,policy⟩,
    fun ⟨yes,_,policy⟩ => ⟨yes,policy⟩⟩

/-- The verified source witness, loader and application use the *same*
reservations that were checked by the monitored driver. -/
theorem Jobs.verified (j : Jobs.{u} b v d t) (yes : verdict d.jobs b.io = 1) :
    ProofVector.Verified d.files (d.receipt b) d.file d.plan d.program d.cold d.rows
      d.packet d.image d.body := by
  have both := j.origin.both
  have src := j.origin.source
  have emit := both.emit
  rw [both.reservation] at emit
  have checked := ((j.decision.passed.mp yes).2.1).checked
  rw [Batch.snapshot,j.origin.copied.quote_eq] at checked
  refine ⟨src,emit,both.stageRV,checked,both.installedRV,?_,?_⟩
  · rw [←both.exact]; exact src.result both.cold emit both.stageRV
  · rw [both.installedRV.suffix]
    exact Simd.VectorMixed.emission_correct src.admitted.checked.valid emit

/-- There is no egress on any driver or policy failure, including a
failed comparison against a reference. The service can still reject. -/
inductive Result (b : Host) (v : Window) : Bool × HostPath.Files → Prop where
  | denied {d : Batch} {t : Trace} (jobs : Jobs.{u} b v d t) (stop : d.allow b = false)
      (why : FirstFault d.plan d.jobs b.io ∨ Walk d.plan d.jobs b.io ∧
        (b.req.check d.file = false ∨ HostFile.referenceOK b.req.ref d.file = false)) :
      Result b v b.unchanged
  | served {d : Batch} {t : Trace} {after : Bool × HostPath.Files} (jobs : Jobs.{u} b v d t) (gate : d.allow b = true)
      (ran : Egress.Outcome b.target b.seed (d.mem v) d.file b.req after) : Result b v after

theorem Origin.finish (o : Origin b v d) (setup : Setup b v)
    (calls : Monitored b.seed d.jobs b.io t) : ∃ after, Result.{u} b v after := by
  have decision := o.prepared.decide.{u} o.input.verified o.source.source calls
  have jobs : Jobs.{u} b v d t := ⟨o,calls,decision⟩
  cases outcome : d.allow b with
  | false => exact ⟨_,.denied jobs outcome (decision.failed.mp outcome)⟩
  | true =>
    obtain ⟨_,ok,ref⟩ := permit_iff.mp outcome
    obtain ⟨after,ran⟩ := Egress.output o.input.verified ok ref o.copied.candidate (setup.target o outcome)
    exact ⟨after,.served jobs outcome ran⟩

/-- Require executions only after successful selection. On the unmonitored
interface trace failure means an actual reached native carry, not a caller
rejection or permission to publish. -/
theorem Setup.native (setup : Setup b v) (selection : attempt b = some (files,ws,cs))
    (calls : ∀ ⦃d⦄, Origin b v d → ∃ t, Invoked b.seed d.jobs b.io t) :
    (∃ after, Result.{u} b v after) ∨
      ∃ d t, Origin b v d ∧ Invoked b.seed d.jobs b.io t ∧ t.overflow b.seed d.jobs b.io := by
  obtain ⟨d,o,_⟩ := setup.begin selection
  obtain ⟨t,tr⟩ := calls o
  cases e : t.clean b.seed d.jobs b.io with
  | false => exact .inr ⟨d,t,o,tr,(tr.failure o.input.verified).mp e⟩
  | true => exact .inl (o.finish setup ⟨tr,e⟩)

end FormLang.Stage2.ProofGate.Vector
