import FormLang.Stage2.ProofHostBuild

/-! A reached proof check has a physical post-RET state. Publication tests
one cell of that state, not a supplied bit or independent receipt. Keep the
whole native execution to project per-claim calls and diagnose failures. -/
namespace FormLang.Stage2.ProofGate.Toolchain
open Scalar (Host Argument)
open ProofDriver (RAM Ports Trace)
open Artifact (Bytes)
open TermQuote (Snapshot)
open ProofSource (Plan)
open HostPort (Window)
open HostedProof (St Event)
open LinuxExec (State)
open ProofInbox (regular)
open HostPath (Parts)

universe u

variable {b : Host} {v w : Window} {x y z : State} {d : Work} {files : Files}
  {cs : List Nat} {cells h : RAM} {p : Plan} {file : Bytes} {vec : Vector.Batch}
  {s : St} {es : List Event} {tr : Trace} {after : Bool × HostPath.Files} {dest : Parts}

structure Check where
  window : Window
  entry : State
  named : St
  events : List Event
  trace : Trace
  final : State

abbrev Check.flag (c : Check) := Port.flag c.window c.final
abbrev Check.send (c : Check) (b : Host) (d : Work) := Port.allow c.window c.final b.req d.file

structure Checked (b : Host) (v : Window) (d : Work) (c : Check) : Prop where
  made : Built b v d
  machine : Port.Native b.seed c.window c.entry b.dirty d.plan d.snapshot d.jobs b.io
    c.named c.events c.trace c.final

/-- No obligation for a failed read, unselected source or rejected build.
The frame is measured before the counted copies. -/
def Services (b : Host) (v : Window) := ∀ ⦃d⦄, Built b v d →
  ∃ w x, Port.Frame w x b.dirty ∧
    Port.Services b.seed d.jobs b.io (Port.regs w (Port.stage w x d.plan d.snapshot))

variable {c : Check}

theorem Built.execute (a : Built b v d) (services : Services b v) : ∃ c, Checked b v d c := by
  obtain ⟨w,x,frame,calls⟩ := services a
  obtain ⟨s,es,tr,y,ran⟩ := frame.execute a.verified a.prepared a.fit calls
  exact ⟨⟨w,x,s,es,tr,y⟩,a,ran⟩

theorem Checked.approved (a : Checked b v d c) :
    c.send b d = approved d.plan d.jobs b.io b.req d.file :=
  (Port.Native.decision.{0} a.machine a.made.verified a.made.source).2.2 _ _

theorem Checked.flag (a : Checked b v d c) : c.flag = ProofDriver.verdict d.jobs b.io :=
  a.machine.verdict

theorem Checked.coverage (a : Checked b v d c) : c.flag = 1 ↔
    Walk d.plan d.jobs b.io ∧ Claims.{u} true d.files d.plan d.snapshot (d.evidence b) ∧
      CheckedHeap.{u} d.plan d.snapshot d.jobs b.io :=
  (a.machine.decision a.made.verified a.made.source).1

theorem Checked.denied (a : Checked b v d c) : c.send b d = false ↔
    FirstFault d.plan d.jobs b.io ∨ Walk d.plan d.jobs b.io ∧
      (b.req.check d.file = false ∨ HostFile.referenceOK b.req.ref d.file = false) := by
  have dec := Prepared.decide.{0} a.made.prepared a.made.verified a.made.source a.machine.observed.measured
  rw [Check.send,a.machine.gate,dec.failed]

theorem Checked.scalarJobs (src : Scalar.Source b files cs y cells)
    (launch : b.jobs files cs y p file h) (a : Checked b v (scalar b files cs y p file h) c) :
    Scalar.Jobs.{u} b files cs y cells p file h := by
  have calls := a.machine.observed.measured.checkers
  have ok := src.link.input.verified
  have report := launch.setup.audit.{u} ok launch.source calls
  exact ⟨src,launch,calls,report,src.link.checked_iff launch (calls.returned ok),
    src.link.checked_gate launch (calls.returned ok)⟩

theorem Checked.vectorJobs (o : Vector.Origin b v vec) (a : Checked b v (vector v vec) c) :
    Vector.Jobs.{u} b v vec c.trace := by
  have calls := a.machine.observed.measured
  exact ⟨o,calls,o.prepared.decide o.input.verified o.source.source calls⟩

theorem Checked.gate (a : Checked b v d c) : c.send b d = true ↔
    c.flag = 1 ∧ Allowed b.seed b.world b.reads.path (d.evidence b) b.req d.file := by
  rw [a.flag]
  cases a.made with
  | scalar src launch =>
    rw [a.approved]
    exact (Checked.scalarJobs.{0} src launch a).gate
  | vector o =>
    rw [Check.send,a.machine.gate]
    exact (Checked.vectorJobs.{0} o a).gate


/-- A failed flag rules out publication for every choice of client
checks, even when an independently supplied transcript would pass. -/
theorem Checked.failure (a : Checked b v d c) (no : c.flag = 0) :
    FirstFault d.plan d.jobs b.io ∧
    (∀ r bs, Port.allow c.window c.final r bs = false) ∧
    ∃ front j back f, d.plan.emit.jobs = front ++ j :: back ∧
      (∀ k ∈ front, ProofDriver.attempt d.jobs b.io k = none) ∧
      ProofDriver.attempt d.jobs b.io j = some f ∧
      (∀ k ∈ back, k ∉ (ProofDriver.run d.jobs b.io).seen ∧ ¬ProofDriver.Called d.jobs b.io k) ∧
      let loc := ProofDriver.locate (d.jobs 12000 + (ProofDriver.wire front).length + 1) f.index j.names
      ProofDriver.read (HostPort.view c.window c.final).mem 12005 7 =
        [0,f.error,f.kind,f.code,f.index,loc.1,loc.2] := by
  have diag := Port.Observed.verdict.{0} a.machine.observed a.made.verified a.made.source a.made.prepared
  have failed := diag.flag.trans (a.flag.symm.trans no)
  refine ⟨diag.rejected.mp failed,fun r bs => ?_,?_⟩
  · change Port.flag c.window c.final = 0 at no
    simp [Port.allow,no]
  · rw [a.machine.words,← a.machine.observed.done.status_eq]
    exact diag.diagnostic failed

end FormLang.Stage2.ProofGate.Toolchain
