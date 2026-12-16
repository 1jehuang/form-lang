import FormLang.Stage2.ProofMounted
import FormLang.Stage2.ProofAudited

/-! Total scalar pipeline for the audited host *algorithm*. The physical
input packets, checker invocations, compiler and service can all fail.
A pre-open fault leaves the entire store unchanged. A service failure
preserves the destination but need not remove a fresh sibling. The caller
between command sites, native returns, stable OS observations and platform
contracts are explicit. Nothing assumes a positive parser, checker, audit,
file-service or compiler result. -/
namespace FormLang.Stage2.ProofGate.Scalar
open Artifact (Bytes)
open ProofInbox
open ProofSource (Plan)
open LinuxExec (Window State)
open NativeTrapRun (World Reliable)
open ProofDriver (RAM Ports CheckedCalls NativeCalls Invocation Carry)

universe u

structure Host where
  seed : Bytes
  reads : Metadata.Inputs
  root : NativeFileProtocol.Identity × Bytes
  target : Egress.Output
  req : HostFile.Request
  window : Window
  initial : State
  hw : World
  counter : Nat
  dirty : RAM
  io : Ports

abbrev Host.world (b : Host) := b.target.store.world b.reads b.root
abbrev Host.mem (b : Host) (y : State) := (LinuxExec.view b.window y).mem
abbrev Host.start (b : Host) (files cs y cells) :=
  Linked b.seed b.reads b.world files cs b.hw b.counter b.window b.initial y cells
abbrev Host.jobs (b : Host) (files cs y p bs h) := Launched files cs (b.mem y) b.dirty p bs h
abbrev Host.pass (b : Host) (p h bs) := approved p h b.io b.req bs
abbrev Host.unchanged (b : Host) : Bool × HostPath.Files := (false,b.target.store.files)

/-- The proof calls are required only on compiler success. Target memory
and kernel frames are required only for approved and admitted requests. -/
structure Setup (b : Host) : Prop where
  mounted : Mounted b.seed b.reads b.target.store b.root
  entry : LinuxExec.Entry b.window b.initial
  hardware : Reliable b.hw
  target : ∀ ⦃files cs y cells⦄, b.start files cs y cells → ∀ ⦃p bs h⦄, b.jobs files cs y p bs h →
    b.pass p h bs = true → b.target.Ready b.seed (b.mem y) bs

def Calls (b : Host) (P : RAM → Prop) : Prop :=
  ∀ ⦃files cs y cells⦄, b.start files cs y cells → ∀ ⦃p bs h⦄, b.jobs files cs y p bs h → P h

structure Source (b : Host) (files : Files) (cs : List Nat) (y : State) (cells : RAM) : Prop where
  link : b.start files cs y cells
  named : NamedClosure b.seed b.reads b.world files

structure Jobs (b : Host) (files : Files) (cs : List Nat) (y : State) (cells : RAM)
    (p : Plan) (bs : Bytes) (h : RAM) : Prop extends Source b files cs y cells where
  launch : b.jobs files cs y p bs h
  checks : CheckedCalls b.seed h b.io
  report : Audited.{u} files p (view p (b.mem y)) h b.io
  gate : b.pass p h bs = true ↔ ProofDriver.verdict h b.io = 1 ∧
    Allowed b.seed b.world b.reads.path (evidence p h b.io) b.req bs
  measured : b.pass p h bs = true ↔ ProofDriver.verdict h b.io = 1 ∧
    ProofGate.measured files cells cs.length (evidence p h b.io) b.req = some bs

/-- Distinct failure classes: an unreadable or unselectable input, no
compilation, first job failure or independent audit/policy rejection,
and finally a reached output branch. -/
inductive Result (b : Host) : Bool × HostPath.Files → Prop where
  | blocked (no : Blocked b.seed b.reads) : Result b b.unchanged
  | rejected {files : Files} {cs : List Nat} {y : State} {cells : RAM} (src : Source b files cs y cells)
      (no : ¬NativeBootstrap.Compiles cs)
      (cleared : b.mem y (NativeElf.base-1) = 0)
      (missing : NativeFileProtocol.extract cells cs.length = none)
      (denied : ∀ t r bs, ¬Allowed b.seed b.world b.reads.path t r bs) : Result b b.unchanged
  | denied {files : Files} {cs : List Nat} {y : State} {cells : RAM} {p : Plan} {bs : Bytes} {h : RAM}
      (jobs : Jobs.{u} b files cs y cells p bs h)
      (stop : b.pass p h bs = false) (why : Denied p h b.io b.req bs) : Result b b.unchanged
  | served {files : Files} {cs : List Nat} {y : State} {cells : RAM} {p : Plan} {bs : Bytes} {h : RAM}
      {after : Bool × HostPath.Files} (jobs : Jobs.{u} b files cs y cells p bs h)
      (permit : b.pass p h bs = true)
      (ran : Egress.Outcome b.target b.seed (b.mem y) bs b.req after) : Result b after

variable {b : Host} {files : Files} {cs : List Nat} {y : State} {cells : RAM} {p : Plan}
  {bs : Bytes} {h : RAM} {after : Bool × HostPath.Files}

private theorem Source.finish (src : Source b files cs y cells) (setup : Setup b)
    (launch : b.jobs files cs y p bs h) (checked : CheckedCalls b.seed h b.io) :
    ∃ after, Result.{u} b after := by
  have verified := src.link.input.verified
  have calls := checked.returned verified
  have audit := launch.setup.audit.{u} verified launch.source checked
  have jobs : Jobs.{u} b files cs y cells p bs h :=
    ⟨src,launch,checked,audit,src.link.checked_iff (r := b.req) launch calls,
      src.link.checked_gate (r := b.req) launch calls⟩
  cases decision : b.pass p h bs with
  | false => exact ⟨_,.denied jobs decision (audit.denied.mp decision)⟩
  | true =>
    obtain ⟨_,check,ref⟩ := approved_iff.mp decision
    obtain ⟨after,ran⟩ := Egress.output verified check ref launch.candidate
      (setup.target src.link launch decision)
    exact ⟨after,.served jobs decision ran⟩

/-- Sufficient to explain a failed carry check: it is never attributed
to any unreached job, stale buffer or independent input. -/
def Exception (b : Host) (bad : RAM → Prop) :=
  ∃ files cs y cells p bs h, Source b files cs y cells ∧ b.jobs files cs y p bs h ∧ bad h

theorem Setup.classify {bad : RAM → Prop} (setup : Setup b)
    (calls : Calls b fun h => CheckedCalls b.seed h b.io ∨ bad h) :
    Survey b.seed b.reads ∧ ((∃ after, Result.{u} b after) ∨ Exception b bad) := by
  refine ⟨setup.mounted.survey,?_⟩
  rcases linked_dispatch (seed := b.seed) setup.mounted.honest setup.mounted.maps setup.entry
      b.counter setup.hardware with stop | ⟨files,cs,y,cells,link⟩
  · exact .inl ⟨_,.blocked stop⟩
  have src : Source b files cs y cells := ⟨link,link.input.named setup.mounted.pages⟩
  rcases link.launch_jobs b.dirty with ⟨no,clear,none,deny⟩ | ⟨p,bs,h,launch⟩
  · exact .inl ⟨_,.rejected src no clear none (fun t r b' allow => by
      cases (deny t r).symm.trans (((link.gate t r).2 b').mpr allow))⟩
  rcases calls link launch with checked | bad
  · exact .inl (src.finish setup launch checked)
  exact .inr ⟨_,_,_,_,_,_,_,src,launch,bad⟩

theorem Setup.run (setup : Setup b) (calls : Calls b fun h => CheckedCalls b.seed h b.io) :
    Survey b.seed b.reads ∧ ∃ after, Result.{u} b after := by
  obtain ⟨survey,stop⟩ := setup.classify.{u} (bad := fun _ => False)
    (fun _ _ _ _ link _ _ _ launch => .inl (calls link launch))
  exact ⟨survey,stop.resolve_right (by rintro ⟨_,_,_,_,_,_,_,_,_,bad⟩; exact bad)⟩

theorem Setup.native (setup : Setup b) (record : RAM → ProofJobs.Job → Invocation)
    (calls : Calls b fun h => NativeCalls b.seed h b.io (record h)) :
    Survey b.seed b.reads ∧ ((∃ after, Result.{u} b after) ∨
      Exception b fun h => Carry b.seed h b.io (record h)) :=
  setup.classify (fun _ _ _ _ link _ _ _ launch => (calls link launch).checked_or_wrapped)

end FormLang.Stage2.ProofGate.Scalar
