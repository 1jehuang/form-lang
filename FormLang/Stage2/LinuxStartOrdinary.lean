import FormLang.Stage2.LinuxStartPartition

/-!
# From three argv strings and a mount, without a Build witness

No parsed source or destination, declaration tree, file list or measured
invocation is supplied. Failures of observations are possible even in a
fixed regular directory. Once two honest loads succeed, agreement on the
import closure suffices to identify the measured normalizer and its reply.
This does not identify caller RAM, FDs, log delivery or write success.
-/
namespace FormLang.Stage2.LinuxStart
open Artifact (Bytes)
open LinuxExec (State returnIP view Steps)
open HostPort (Window Deep Event)
open HostedDriver (Build Transfer Launch requestState errorBytes)
open HostedCompile hiding Event
open ProofInbox (observations load)
open ProofImports (Resolved)
open ProofGate (Files)
open ProofJobs (Cells)
open ProofDriver (Invocation Same)
open ProofDriver.Budget (invoke)

variable {j : Build} {w : Window} {prog : Bytes} {x final : State} {k : Transfer} {logs : List Event}
  {files : Files} {imp root : Cells} {limit : Nat} {r : Invocation}

open ProofInbox (regular Directory Agrees rootName)
open ProofInbox.Metadata (Inputs)
open HostedFile (ReadReplies WriteReplies)
universe v

/-- The record packages the environment for the ordinary command. Its
unused indices are overwritten in the only branch that accesses them. -/
def ordinary (seed : Bytes) (n : Nat) (e : Inputs) (world : Directory) (out : Bytes)
    (rd : ReadReplies) (wr : WriteReplies) (root : (rootName e.path).isSome = true) : Build :=
  ⟨seed,n,e,world,(rootName e.path).get root,[],⟨⟨[],[],[]⟩,[]⟩,HostPath.parts out,rd,wr⟩

theorem ordinary_process {seed out : Bytes} {e : Inputs} {world : Directory}
    (ok : LinuxSeed.verify seed = true) (mount : HostedCompile.Resolve.Mounted e world)
    (stack : HostPort.Stack w) (deep : Deep w (256+HostedDriver.depth))
    (iso : HostPort.Nested.Isolated w) (args : Args.Initial w x prog e.path out)
    (root : (rootName e.path).isSome = true) (follow : e.followRoot = true)
    (src : e.path.head? ≠ some 45) (dst : out.head? ≠ some 45) (short : out.length < 4096)
    (legal : HostPath.Legal 3 (HostPath.parts out).name)
    (rd : ReadReplies) (wr : WriteReplies) (n : Nat) :
    let j := ordinary seed n e world out rd wr root
    Machine j w prog x ∧ j.target.raw = out ∧
      Process.{v} j w prog x (load (observations e.env) e.path) (admission e) := by
  obtain ⟨raw,sep⟩ := HostPath.parts_exact.mp (rfl : HostPath.parts out = _)
  have machine : Machine (ordinary seed n e world out rd wr root) w prog x :=
    ⟨ok,mount,stack,deep,iso,by change Args.Initial w x prog e.path (HostPath.parts out).raw; rwa [raw],
      follow,ProofInbox.rootName_iff.mp (Option.some_get root).symm,src,raw.symm ▸ dst,
      raw.symm ▸ short,sep,legal⟩
  exact ⟨machine,raw,machine.partition⟩

variable {other : Build} {g : Window} {name : Bytes} {y : State}
  {gs : Files} {left right : Cells} {u : Invocation}

/-- Transfer an actual observed closure to another honest acquisition.
Only the paths reached from the first directory must agree. -/
theorem Machine.same_load (h : Machine j w prog x) (alt : Machine other g name y)
    (path : other.input.path = j.input.path) (same : Agrees j.world other.world j.input.path)
    (a : ProofInbox.load (observations j.input.env) j.input.path = some files)
    (b : ProofInbox.load (observations other.input.env) other.input.path = some gs) :
    files = gs ∧ admission j.input = admission other.input := by
  have first := ProofInbox.load_regular_of_agrees h.mount.honest.read.stable a same
  have second := ProofInbox.load_regular alt.mount.honest.read.stable b
  rw [path] at second
  have eq := Option.some.inj (first.symm.trans second)
  exact ⟨eq,by rw [admission,admission,a,b,eq]⟩

/-- This identifies the *entire* sparse invocation, even if it reports a
nonzero status. Physical outputs use the mapped-word equality from the
corresponding occurrence, not equality of whole physical memories. -/
theorem Machine.same_measurement (h : Machine j w prog x) (alt : Machine other g name y)
    (path : other.input.path = j.input.path) (same : Agrees j.world other.world j.input.path)
    (a : ProofInbox.load (observations j.input.env) j.input.path = some files)
    (b : ProofInbox.load (observations other.input.env) other.input.path = some gs)
    (m : Normalize.Measured j.seed files imp root r)
    (n : Normalize.Measured other.seed gs left right u) :
    files = gs ∧ imp = left ∧ root = right ∧ r = u := by
  cases (h.same_load alt path same a b).1
  have eq := Option.some.inj ((ProofImports.resolve_iff.mpr m.resolved).symm.trans
    (ProofImports.resolve_iff.mpr n.resolved))
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
  have seed : j.seed = other.seed := Option.some.inj
    ((beq_iff_eq.mp h.verified).symm.trans (beq_iff_eq.mp alt.verified))
  rw [←seed] at n
  exact ⟨rfl,rfl,rfl,(m.eq n.at_count).1⟩

end FormLang.Stage2.LinuxStart
