import FormLang.Stage2.ProofHostCheck

/-!
# Publication, refusal and the consumer's lookup

An unreadable source, a compiler failure, a failed check, a client refusal
and an invalid path make no change to storage. A reached command-4 failure
preserves the destination, but may leave a staging sibling. On success,
the source receipt, proof-call trace and cold execution are for the very
bytes installed, not an arbitrary re-compilation or reservation image.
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

variable {b : Host} {v w : Window} {x y z : State} {d : Work} {files : Files}
  {cs : List Nat} {cells h : RAM} {p : Plan} {file : Bytes} {vec : Vector.Batch}
  {s : St} {es : List Event} {tr : Trace} {after : Bool × HostPath.Files} {dest : Parts}
variable {c : Check}

/-- The OS contract is needed only if this physical call authorizes
opening the file. It does not assume success, even of the first open. -/
def Target (b : Host) (v : Window) := ∀ ⦃d c⦄, Checked b v d c → c.send b d = true →
  b.target.Ready b.seed d.memory d.file

inductive Outcome (b : Host) (v : Window) : Bool × HostPath.Files → Prop where
  | stopped (no : Stopped b) : Outcome b v b.unchanged
  | denied {d : Work} {c : Check} (checked : Checked b v d c) (flag : c.send b d = false)
      (reason : FirstFault d.plan d.jobs b.io ∨ Walk d.plan d.jobs b.io ∧
        (b.req.check d.file = false ∨ HostFile.referenceOK b.req.ref d.file = false)) :
      Outcome b v b.unchanged
  | served {d : Work} {c : Check} {after : Bool × HostPath.Files} (checked : Checked b v d c) (flag : c.send b d = true)
      (effect : Egress.Outcome b.target b.seed d.memory d.file b.req after) : Outcome b v after

theorem Checked.publish (a : Checked b v d c) (target : Target b v) : ∃ after, Outcome b v after := by
  cases yes : c.send b d with
  | false => exact ⟨_,.denied a yes (a.denied.mp yes)⟩
  | true =>
    obtain ⟨_,_,client,ref⟩ := a.gate.mp yes
    obtain ⟨_,effect⟩ := Egress.output a.made.verified client ref a.made.candidate (target a yes)
    exact ⟨_,.served a yes effect⟩

theorem run (boot : Vector.Boot b v) (calls : Services b v) (target : Target b v) :
    Survey b.seed b.reads ∧ ∃ after, Outcome b v after := by
  obtain ⟨survey,stop|⟨d,built⟩⟩ := dispatch boot
  · exact ⟨survey,_,.stopped stop⟩
  obtain ⟨_,a⟩ := built.execute calls
  exact ⟨survey,a.publish target⟩

theorem Outcome.preserved (out : Outcome b v after) (no : after.1 = false) (arg : Argument b dest) :
    b.read after dest = b.read b.unchanged dest := by
  cases out with
  | stopped | denied => rfl
  | served checked _ effect =>
    cases effect with
    | invalid => rfl
    | issued sent =>
      cases arg.candidate checked.made.candidate sent
      exact sent.entry.trans (ite_eq_right (by simp [no]))

structure Installed (b : Host) (v : Window) (after : Bool × HostPath.Files) (dest : Parts)
    (file : Bytes) (d : Work) (c : Check) : Prop where
  success : after.1 = true
  entry : b.read after dest = some file
  checked : Checked b v d c
  flag : c.flag = 1
  send : c.send b d = true
  exact : d.file = file
  sent : Egress.Issued b.target b.seed d.memory file b.req dest after
  committed : Egress.Committed b.target.buf (b.target.plan b.seed d.memory dest) dest
  written : b.target.obs.stage.contents = file
  reference : ∀ u, b.req.ref = .supplied u → u.contents = file
  allowed : Allowed b.seed b.world b.reads.path (d.evidence b) b.req file

theorem Outcome.installed (out : Outcome b v after) (yes : after.1 = true) :
    ∃ dest file d c, Installed b v after dest file d c := by
  cases out with
  | stopped | denied => exact False.elim (Bool.false_ne_true yes)
  | served checked gate effect =>
    obtain ⟨dest,sent,entry,same,commit⟩ := effect.consumed yes
    obtain ⟨flag,allow⟩ := checked.gate.mp gate
    obtain ⟨_,_,_,_,_,ref⟩ := sent.committed yes
    exact ⟨dest,_,_,_,yes,entry,checked,flag,gate,rfl,sent,commit,same,ref,allow⟩

theorem Outcome.consumed (out : Outcome b v after) (yes : after.1 = true) (arg : Argument b dest)
    (lookup : b.read after dest = some file) : ∃ d c, Installed b v after dest file d c := by
  obtain ⟨other,bs,d,c,ok⟩ := out.installed yes
  have sent := ok.sent
  rw [← ok.exact] at sent
  have eq := arg.candidate ok.checked.made.candidate sent
  subst other
  cases Option.some.inj (ok.entry.symm.trans lookup)
  exact ⟨d,c,ok⟩


variable (ok : Installed b v after dest file d c)
include ok

theorem Installed.unique {seed : Bytes} {t : Transcript} {other : Bytes}
    (pass : receiptAny seed (regular b.world) b.reads.path t other = true) :
    seed = b.seed ∧ other = file := receiptAny_unique pass ok.allowed.1

theorem Installed.claims : Walk d.plan d.jobs b.io ∧
    Claims.{u} true d.files d.plan d.snapshot (d.evidence b) ∧
    CheckedHeap.{u} d.plan d.snapshot d.jobs b.io := ok.checked.coverage.mp ok.flag

/-- A fresh consumer either gets the scalar cold-application theorem or
mixed-machine byte-level simulation. Both branches identify the *same*
file found at this destination and the same job evidence as the caller. -/
def Cold (b : Host) (d : Work) (file : Bytes) : Prop :=
  (∃ cs cells ast xs,
    NativeFileProtocol.extract cells cs.length = some file ∧
    ScalarImage.{u} d.files cs (d.evidence b) file d.memory d.plan ast xs ∧
    ScalarImage.{u} d.files cs (d.evidence b) file cells d.plan ast xs ∧
    d.snapshot = view d.plan cells ∧ NativeBootstrap.Application ast file ∧
    NativeTrapRun.Runnable ast file) ∨
  (∃ p m rows packet image body,
    NativeFileProtocol.extract d.memory d.length = some file ∧
    NativeFileProtocol.extract (ProofVector.post p m) d.length = some file ∧
    ProofVector.Verified d.files (d.evidence b) file d.plan p m rows packet image body ∧
    d.snapshot.image = rows.flatten ∧
    Simd.VectorMixed.Correct p.image image (file.drop 0x5000))

theorem Installed.cold : Cold.{u} b d file := by
  obtain ⟨_,_,checked,flag,_,rfl,_,_,_,_,allow⟩ := ok
  cases checked.made with
  | scalar src launch =>
    obtain ⟨_,rv,q,ast,xs,ximage,rimage,quotes⟩ := src.link.images.{u} allow
    have eq := launch.source.unique ximage.verified.source
    subst q
    exact .inl ⟨_,_,_,_,rv,ximage,rimage,quotes,rimage.application,rimage.runnable⟩
  | vector origin =>
    have jobs := Checked.vectorJobs.{u} origin checked
    have data := jobs.verified (checked.flag.symm.trans flag)
    have copied := origin.copied
    exact .inr ⟨_,_,_,_,_,_,copied.linux,copied.cold,data,copied.isa,data.correct⟩

omit ok in
theorem end_to_end (boot : Vector.Boot b v) (calls : Services b v) (target : Target b v) :
    Survey b.seed b.reads ∧ ∃ after, Outcome b v after ∧
      (after.1 = false → ∀ s, Argument b s → b.read after s = b.read b.unchanged s) ∧
      (after.1 = true → ∃ s file d c, Installed b v after s file d c ∧
        Claims.{u} true d.files d.plan d.snapshot (d.evidence b) ∧ Cold.{u} b d file) := by
  obtain ⟨survey,after,out⟩ := run boot calls target
  refine ⟨survey,after,out,fun no _ => out.preserved no,fun yes => ?_⟩
  obtain ⟨s,file,d,c,done⟩ := out.installed yes
  exact ⟨s,file,d,c,done,done.claims.2.1,done.cold⟩

end FormLang.Stage2.ProofGate.Toolchain
