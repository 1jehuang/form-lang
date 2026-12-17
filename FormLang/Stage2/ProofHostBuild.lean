import FormLang.Stage2.ProofPortFits
import FormLang.Stage2.ProofPortEvents

/-!
# Dispatch the observed source before asking for any proof replies

A scalar block and a vector plan cannot both be selected. A failed scalar
reservation is not a vector fallback. Every successful compilation supplies
its actual RAM, candidate, proof input and exact file bytes, on either path.
This is the artifact algorithm. The source front end, staging copies and
inter-command control are specified functions, not fetched caller code.
-/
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

structure Work where
  files : Files
  plan : Plan
  snapshot : Snapshot
  memory : RAM
  length : Nat
  file : Bytes
  jobs : RAM

def scalar (b : Host) (files : Files) (cs : List Nat) (y : State) (p : Plan) (file : Bytes) (h : RAM) : Work :=
  ⟨files,p,view p (b.mem y),b.mem y,cs.length,file,h⟩

def vector (v : Window) (d : Vector.Batch) : Work :=
  ⟨d.files,d.plan,d.snapshot v,d.mem v,d.program.text.length,d.file,d.jobs⟩

abbrev Work.evidence (d : Work) (b : Host) := ProofGate.evidence d.plan d.jobs b.io

inductive Built (b : Host) (v : Window) : Work → Prop where
  | scalar {files cs y cells p file h} (src : Scalar.Source b files cs y cells)
      (launch : b.jobs files cs y p file h) : Built b v (Toolchain.scalar b files cs y p file h)
  | vector {d} (origin : Vector.Origin b v d) : Built b v (Toolchain.vector v d)

inductive Stopped (b : Host) : Prop where
  | blocked (no : Blocked b.seed b.reads) (none : Vector.attempt b = none)
      (denied : ∀ t bs, receiptAny b.seed (Vector.observed b) b.reads.path t bs ≠ true)
  | rejected {files cs y cells} (src : Scalar.Source b files cs y cells)
      (no : ¬NativeBootstrap.Compiles cs) (cleared : b.mem y (NativeElf.base-1) = 0)
      (missing : NativeFileProtocol.extract cells cs.length = none)
      (denied : ∀ t r bs, ¬Allowed b.seed b.world b.reads.path t r bs)

variable {b : Host} {v w : Window} {x y z : State} {d : Work} {files : Files}
  {cs : List Nat} {cells h : RAM} {p : Plan} {file : Bytes} {vec : Vector.Batch}
  {s : St} {es : List Event} {tr : Trace} {after : Bool × HostPath.Files} {dest : Parts}

theorem Built.prepared (a : Built b v d) : Prepared d.plan d.snapshot b.dirty d.jobs := by
  cases a with
  | scalar _ launch => exact launch.setup
  | vector o => exact o.prepared

theorem Built.fit (a : Built b v d) : Port.Fits d.snapshot := by
  cases a with
  | scalar _ launch => exact Port.scalar_fits (b := b) launch
  | vector o => exact Port.vector_fits o

theorem Built.source (a : Built b v d) : From true d.files d.plan := by
  cases a with
  | scalar _ launch => exact launch.source
  | vector o => exact o.source.source

theorem Built.verified (a : Built b v d) : LinuxSeed.verify b.seed = true := by
  cases a with
  | scalar src _ => exact src.link.input.verified
  | vector o => exact o.input.verified

theorem Built.candidate (a : Built b v d) : HostFile.candidate d.memory d.length = some d.file := by
  cases a with
  | scalar _ launch => exact launch.candidate
  | vector o => exact o.copied.candidate

/-- Mounted reads and a compiler entry lead to a definite branch; slot
37 safety is required only on an actually prepared vector packet. -/
theorem dispatch (setup : Vector.Boot b v) :
    Survey b.seed b.reads ∧ (Stopped b ∨ ∃ d, Built b v d) := by
  refine ⟨setup.mounted.survey,?_⟩
  rcases linked_dispatch (seed := b.seed) setup.mounted.honest setup.mounted.maps setup.entry
      b.counter setup.hardware with blocked | ⟨files,cs,y,cells,link⟩
  · cases eq : Vector.attempt b with
    | none => exact .inl (.blocked blocked eq (Vector.rejected blocked eq))
    | some args =>
      obtain ⟨files,ws,cs⟩ := args
      obtain ⟨d,o,_⟩ := setup.begin eq
      exact .inr ⟨_,.vector o⟩
  have src : Scalar.Source b files cs y cells := ⟨link,link.input.named setup.mounted.pages⟩
  rcases link.launch_jobs b.dirty with ⟨no,clear,missing,deny⟩ | ⟨p,file,h,launch⟩
  · exact .inl (.rejected src no clear missing fun t r bs allow => by
      cases (deny t r).symm.trans (((link.gate t r).2 bs).mpr allow))
  exact .inr ⟨_,.scalar src launch⟩

end FormLang.Stage2.ProofGate.Toolchain
