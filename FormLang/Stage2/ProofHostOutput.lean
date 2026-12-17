import FormLang.Stage2.ProofHostResult
import FormLang.Stage2.ProofFileRun

/-!
# Connect the measured proof and file slots

The software decides whether to open using the slot-21 post-RET flag and
the two client tests. Only that branch requires the packet and storage
contracts. The independent file-effect classification is checked against
the actual slot-20 flag, for success and failure. The caller copies are
modeled and the two invocations have independent frame mappings.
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

open HostedFile (ReadReplies)
open FileSlot (mem)
open NativePublication (count)

variable {b : Host} {v w : Window} {x y z : State} {d : Work} {files : Files}
  {cs : List Nat} {cells h : RAM} {p : Plan} {file : Bytes} {vec : Vector.Batch}
  {s : St} {es : List Event} {tr : Trace} {after : Bool × HostPath.Files} {dest : Parts}
variable {c : Check}

/-- The raw service replies and initial caller words must be representable
as physical words. No service result is postulated. -/
def Representable (b : Host) (v : Window) :=
  ∀ ⦃d c⦄, Checked b v d c → c.send b d = true → FileSlot.Fits b.target d.memory d.file

structure Output where
  window : Window
  entry : State
  named : HostedFile.St
  events : List Event
  final : State

abbrev Output.flag (o : Output) := mem o.window o.final 50005
abbrev Output.bytes (o : Output) (d : Work) :=
  HostPacking.pack 4 (HostPath.cells (mem o.window o.final) 3700000 (count d.memory))

/-- The two physical returns, tied to the same compiler memory and the
same bytes and OS observations. No post-RET field is an external oracle. -/
structure Served (b : Host) (v : Window) (rd : ReadReplies) (d : Work) (c : Check)
    (o : Output) (after : Bool × HostPath.Files) : Prop where
  proof : Checked b v d c
  gate : c.send b d = true
  machine : FileSlot.Native b.seed o.window o.entry (b.target.raw d.memory) rd
    (HostedFile.Egress.canonical b.target) o.named o.events o.final
  effect : Egress.Outcome b.target b.seed d.memory d.file b.req after
  accepted : o.flag = 1 ↔ after.1 = true

variable {rd : ReadReplies} {o : Output}

theorem Checked.output (checked : Checked b v d c) (gate : c.send b d = true)
    (target : Target b v) (fit : Representable b v) (rd : ReadReplies) :
    ∃ o after, Served b v rd d c o after := by
  obtain ⟨_,_,check,ref⟩ := checked.gate.mp gate
  obtain ⟨w,x,s,es,y,after,ran,out,yes⟩ := FileSlot.write checked.made.verified checked.made.candidate
    (target checked gate) (fit checked gate) rd check ref
  exact ⟨⟨w,x,s,es,y⟩,after,checked,gate,ran,out,yes⟩

variable (served : Served b v rd d c o after)
include served

/-- The entire original compiler buffer survives even a failed slot 20.
This is read in the physical return state rather than from the file reply. -/
theorem Served.buffer : o.bytes d = some d.file := by
  have cand := served.proof.made.candidate
  have limit : 3700000 + count d.memory ≤ 10000000 := by
    have hi : d.memory 5242879 ≤ 5489664 := (HostFile.candidate_exact.mp cand).2.1.2
    change 3700000 + (d.memory 5242879 - 5242880) ≤ 10000000
    omega
  have mode : b.target.raw d.memory 50000 = 3 := (Egress.header cand b.target.buf b.target.ptr).1
  have cells : HostPath.cells (mem o.window o.final) 3700000 (count d.memory) =
      HostPath.cells (b.target.raw d.memory) 3700000 (count d.memory) := by
    apply HostedFile.cells_eq
    intro i hi
    have below : 3700000+i < LinuxSeed.hostWords := by unfold LinuxSeed.hostWords; omega
    have safe := HostedFile.caller (i := 3700000+i) (by omega) (by omega)
    exact (served.machine.frame safe below (.inl (by omega))).trans (served.machine.start _ below)
  rw [Output.bytes,cells,Egress.Output.raw,Egress.copied]
  exact (candidate_span cand).2.1

theorem Served.installed (yes : o.flag = 1) : ∃ dest, Installed b v after dest d.file d c := by
  have success := served.accepted.mp yes
  obtain ⟨dest,sent,entry,same,commit⟩ := served.effect.consumed success
  obtain ⟨flag,allow⟩ := served.proof.gate.mp served.gate
  obtain ⟨_,_,_,_,_,ref⟩ := sent.committed success
  exact ⟨dest,success,entry,served.proof,flag,served.gate,rfl,sent,commit,same,ref,allow⟩

theorem Served.unchanged (no : o.flag ≠ 1) (arg : Argument b dest) :
    b.read after dest = b.read b.unchanged dest := by
  have result : Outcome b v after := .served served.proof served.gate served.effect
  exact result.preserved (Bool.eq_false_iff.mpr (fun h => no (served.accepted.mpr h))) arg


omit served in
/-- Trace-shaped result for the two fetched callers. There is no file
service or hidden file transition on either early-stop branch. -/
inductive Result (b : Host) (v : Window) (rd : ReadReplies) : Bool × HostPath.Files → Prop where
  | stopped (no : Stopped b) : Result b v rd b.unchanged
  | denied {work : Work} {call : Check} (checked : Checked b v work call)
      (no : call.send b work = false) : Result b v rd b.unchanged
  | served {work : Work} {call : Check} {out : Output} {result : Bool × HostPath.Files}
      (sent : Served b v rd work call out result) : Result b v rd result

omit served in
theorem Result.outcome (result : Result b v rd after) : Outcome b v after := by
  cases result with
  | stopped no => exact .stopped no
  | denied a no => exact .denied a no (a.denied.mp no)
  | served sent => exact .served sent.proof sent.gate sent.effect

omit served in
theorem Result.success (result : Result b v rd after) (yes : after.1 = true) :
    ∃ d c o dest, Served b v rd d c o after ∧ o.flag = 1 ∧ c.flag = 1 ∧ o.bytes d = some d.file ∧
      Installed b v after dest d.file d c ∧ Claims.{u} true d.files d.plan d.snapshot (d.evidence b) ∧
      Cold.{u} b d d.file := by
  cases result with
  | stopped | denied => exact False.elim (Bool.false_ne_true yes)
  | served sent =>
    have reported := sent.accepted.mpr yes
    obtain ⟨_,proof⟩ := sent.installed reported
    exact ⟨_,_,_,_,sent,reported,proof.flag,sent.buffer,proof,proof.claims.2.1,proof.cold⟩

omit served in
theorem native (boot : Vector.Boot b v) (calls : Services b v) (target : Target b v)
    (fit : Representable b v) (rd : ReadReplies) :
    Survey b.seed b.reads ∧ ∃ after, Result b v rd after ∧
      (after.1 = false → ∀ s, Argument b s → b.read after s = b.read b.unchanged s) ∧
      (after.1 = true → ∃ d c o dest, Served b v rd d c o after ∧ o.flag = 1 ∧ c.flag = 1 ∧
        o.bytes d = some d.file ∧ Installed b v after dest d.file d c ∧
        Claims.{u} true d.files d.plan d.snapshot (d.evidence b) ∧ Cold.{u} b d d.file) := by
  obtain ⟨survey,which⟩ := dispatch boot
  have runs : ∃ after, Result b v rd after := by
    rcases which with no|⟨_,built⟩
    · exact ⟨_,.stopped no⟩
    obtain ⟨c,checked⟩ := built.execute calls
    cases pass : c.send b _ with
    | false => exact ⟨_,.denied checked pass⟩
    | true =>
      obtain ⟨_,_,out⟩ := checked.output pass target fit rd
      exact ⟨_,.served out⟩
  obtain ⟨after,result⟩ := runs
  exact ⟨survey,after,result,fun no _ => result.outcome.preserved no,result.success⟩

end FormLang.Stage2.ProofGate.Toolchain
