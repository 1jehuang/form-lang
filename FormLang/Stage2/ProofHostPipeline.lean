import FormLang.Stage2.ProofHostSource
import FormLang.Stage2.HostedFileIngress

/-!
# Read calls, assembler, native compilation, proof driver and file return

All data paths refer to the same mounted inputs, plan, compiler RAM,
proof evidence, candidate bytes and consumer lookup. A caller cut remains
between invocations. The packet and storage requirements do not request a
successful syscall, a successful checker, or even a complete acquisition.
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

open HostedFile (ReadReplies WriteReplies)
variable {b : Host} {v w : Window} {x y z : State} {d : Work} {files : Files}
  {cs : List Nat} {cells h : RAM} {p : Plan} {file : Bytes} {vec : Vector.Batch}
  {s : St} {es : List Event} {tr : Trace} {after : Bool × HostPath.Files} {dest : Parts}
variable {c : Check}
variable {rd : ReadReplies} {wr : WriteReplies} {o : Output}

def Supplied (b : Host) (v : Window) (d : Work) := ∃ ws cs y, Feed b v d ws cs y

/-- Refusal includes every stage and, in the last case, the actual
preserved compiler buffer and the file service's measured negative bit. -/
inductive Failure (b : Host) (v : Window) (rd : ReadReplies) : Bool × HostPath.Files → Prop where
  | blocked (no : Blocked b.seed b.reads) (none : Vector.attempt b = none)
      (denied : ∀ t bs, receiptAny b.seed (Vector.observed b) b.reads.path t bs ≠ true) :
      Failure b v rd b.unchanged
  | compiler {fs : Files} {cs : List Nat} {y : State} {cells : RAM} {p : Plan} (src : Scalar.Source b fs cs y cells) (origin : From true fs p)
      (feed : Supply b p [] cs) (run : XCompiler b.seed cs b.window b.initial y)
      (bad : ¬NativeBootstrap.Compiles cs) (clear : b.mem y (NativeElf.base-1) = 0)
      (missing : NativeFileProtocol.extract cells cs.length = none) : Failure b v rd b.unchanged
  | denied {d : Work} {c : Check} (feed : Supplied b v d) (checked : Checked b v d c) (no : c.send b d = false)
      (fault : FirstFault d.plan d.jobs b.io ∨ Walk d.plan d.jobs b.io ∧
        (b.req.check d.file = false ∨ HostFile.referenceOK b.req.ref d.file = false)) :
      Failure b v rd b.unchanged
  | storage {d : Work} {c : Check} {out : Output} {result : Bool × HostPath.Files} (feed : Supplied b v d) (sent : Served b v rd d c out result)
      (allow : c.flag = 1) (no : out.flag ≠ 1) (buffer : out.bytes d = some d.file) :
      Failure b v rd result

structure Success (b : Host) (v : Window) (rd : ReadReplies) (after : Bool × HostPath.Files)
    (d : Work) (c : Check) (o : Output) (dest : Parts) : Prop where
  feed : Supplied b v d
  sent : Served b v rd d c o after
  file_flag : o.flag = 1
  proof_flag : c.flag = 1
  buffer : o.bytes d = some d.file
  installed : Installed b v after dest d.file d c
  claims : Claims.{u} true d.files d.plan d.snapshot (d.evidence b)
  heap : CheckedHeap.{u} d.plan d.snapshot d.jobs b.io
  cold : Cold.{u} b d d.file
  exclusive : ∀ ⦃seed t other⦄, receiptAny seed (regular b.world) b.reads.path t other = true →
    seed = b.seed ∧ other = d.file

theorem Result.failed (r : Result b v rd after) (boot : Vector.Boot b v) (safe : AssemblerSafe b)
    (no : after.1 = false) : Failure b v rd after := by
  cases r with
  | stopped stop =>
    cases stop with
    | blocked denied none reason => exact .blocked denied none reason
    | rejected src bad clear missing _ =>
      obtain ⟨_,origin,feed,run⟩ := rejected_feed boot safe src
      exact .compiler src origin feed run bad clear missing
  | denied checked flag => exact .denied (checked.made.feed boot safe) checked flag (checked.denied.mp flag)
  | served sent =>
    have neg := mt sent.accepted.mp (Bool.eq_false_iff.mp no)
    exact .storage (sent.proof.made.feed boot safe) sent (sent.proof.gate.mp sent.gate).1 neg sent.buffer

theorem Result.succeeded (r : Result b v rd after) (boot : Vector.Boot b v) (safe : AssemblerSafe b)
    (yes : after.1 = true) : ∃ d c o dest, Success.{u} b v rd after d c o dest := by
  obtain ⟨_,_,_,_,sent,reported,allow,buf,installed,claims,cold⟩ := r.success.{u} yes
  exact ⟨_,_,_,_,sent.proof.made.feed boot safe,sent,reported,allow,buf,installed,claims,
    installed.claims.2.2,cold,fun _ _ _ => installed.unique⟩

theorem integrated (boot : Vector.Boot b v) (reads : HostedFile.Ingress.Ready b.reads)
    (safe : AssemblerSafe b) (calls : Services b v) (target : Target b v) (fits : Representable b v)
    (rd : ReadReplies) (wr : WriteReplies) :
    HostedFile.Ingress.Runs b.seed b.reads b.world wr ∧
    ∃ after, Result b v rd after ∧
      (after.1 = false → Failure b v rd after ∧
        ∀ dest, Argument b dest → b.read after dest = b.read b.unchanged dest) ∧
      (after.1 = true → ∃ d c o dest, Success.{u} b v rd after d c o dest) := by
  obtain ⟨survey,after,r,keep,_⟩ := native.{u} boot calls target fits rd
  exact ⟨HostedFile.Ingress.survey boot.mounted.verified boot.mounted.honest survey reads wr,
    after,r,fun no => ⟨r.failed boot safe no,keep no⟩,r.succeeded boot safe⟩

end FormLang.Stage2.ProofGate.Toolchain
