import FormLang.Stage2.ProofPortStage
import FormLang.Stage2.HostedProofResult
import FormLang.Stage2.HostPortVerified

/-!
# Fetched execution of slot 21 with measured returning services

Assemble the host caller from the prepared job spans. Execute its checked
source through the verified Linux call sites, project the guest traces and
read the verdict back from translated RAM. The dispatcher body between a
fetched CALL and its matching RET remains a service effect: nested callers
and guests agree on every guest word, not necessarily on private registers,
stack layout or the translation used internally during dispatch.
-/
namespace FormLang.Stage2.ProofGate.Port
open ProofDriver (RAM Ports Trace Invocation Same)
open HostedProof (St Event Recorded Projection Clean Nested)
open Artifact (Bytes)
open TermQuote (Snapshot)
open ProofSource (Plan)
open HostPort (Window Entry Stack Steps Returned Mapped)
open LinuxExec (State returnIP)
open LinuxSeed (imageBase address)

universe u
variable {seed file : Bytes} {files : Files} {dirty h : RAM} {io : Ports} {p : Plan} {snap : Snapshot}
  {w : Window} {x y : State} {s : St} {es : List Event} {tr : Trace} {r : HostFile.Request}

abbrev regs (w : Window) (x : State) := (NamedScalar.view 22 (HostPort.view w x)).regs
abbrev flag (w : Window) (y : State) := (HostPort.view w y).mem 12005
abbrev service (seed : Bytes) := HostedProof.ports seed (Clean seed)

/-- The caller before installing the counted proof request. -/
structure Frame (w : Window) (x : State) (dirty : RAM) : Prop where
  stack : Stack w
  entry : Entry w x
  mapped : Mapped w x.mem dirty

theorem frame (stack : Stack w) (entry : Entry w x) : Frame w x (HostPort.view w x).mem :=
  ⟨stack,entry,fun _ _ => rfl⟩

/-- Here x is the state before installation. -/
structure Native (seed : Bytes) (w : Window) (x : State) (dirty : RAM) (p : Plan) (snap : Snapshot)
    (h : RAM) (io : Ports) (s : St) (es : List Event) (tr : Trace) (y : State) : Prop where
  ready : Frame w x dirty
  prepare : Prepared p snap dirty h
  laid : HostPort.Rel w x {(HostPort.view w x) with mem := h} (stage w x p snap)
  observed : Observed seed h io (regs w (stage w x p snap)) s es tr
  trace : ∃ start, address seed 21 = some (imageBase + start) ∧
    Steps seed w (service seed) [] start (stage w x p snap) returnIP y es
  result : Returned w (stage w x p snap) s y

theorem Observed.native (obs : Observed seed h io (regs w (stage w x p snap)) s es tr)
    (ok : LinuxSeed.verify seed = true) (start : Frame w x dirty)
    (a : Prepared p snap dirty h) (fit : Fits snap) : ∃ y, Native seed w x dirty p snap h io s es tr y := by
  have loaded := staged a fit start.entry start.mapped
  obtain ⟨ip,y,addr,path,ret⟩ := HostPort.verified_proof_of_mapped ok start.stack loaded.toEntry
    loaded.ram obs.path obs.issued
  exact ⟨y,start,a,loaded,obs,⟨ip,addr,path⟩,ret⟩

/-- Observe the verdict in translated RAM, not a supplied success bit. The
same mapping reads back all 28 result words from that very execution. -/
theorem returned_receipts (done : HostedProof.Executed h io s es) (ret : Returned w x s y)
    (ok : flag w y = 1) : HostedProof.Receipts h io (HostPort.view w y).mem := by
  have v : flag w y = ProofDriver.verdict h io :=
    (ret.ram 12005 (by decide)).trans done.verdict_eq
  have pass := ProofDriver.verdict_iff.mp (v.symm.trans ok)
  refine ⟨pass,(done.receipts pass).trans ?_⟩
  intro i hi
  unfold HostedProof.ResultCell at hi
  exact ret.ram i (by unfold LinuxSeed.hostWords; omega)

variable (run : Native seed w x dirty p snap h io s es tr y)
include run

theorem Native.verdict : flag w y = ProofDriver.verdict h io :=
  (run.result.ram 12005 (by decide)).trans run.observed.done.verdict_eq

theorem Native.receipts (ok : flag w y = 1) : HostedProof.Receipts h io (HostPort.view w y).mem :=
  returned_receipts run.observed.done run.result ok

theorem Native.words : ProofDriver.read (HostPort.view w y).mem 12005 7 =
    ProofDriver.status (h 12000) (ProofDriver.run h io) := by
  refine Eq.trans ?_ run.observed.done.status_eq
  apply List.map_congr_left
  intro i hit
  have bound := List.mem_range.mp hit
  exact run.result.ram _ (by unfold LinuxSeed.hostWords; omega)

def allow (w : Window) (y : State) (r : HostFile.Request) (file : Bytes) :=
  flag w y == 1 && r.check file && HostFile.referenceOK r.ref file

theorem Native.gate : allow w y r file = permit h io r file := by
  rw [allow,run.verdict,permit]

theorem Native.decision (ok : LinuxSeed.verify seed = true) (src : From true files p) :
    (flag w y = 1 ↔ Walk p h io ∧ Claims.{u} true files p snap (evidence p h io) ∧
      CheckedHeap.{u} p snap h io) ∧
    (flag w y = 0 ↔ FirstFault p h io) ∧
    ∀ r file, allow w y r file = approved p h io r file := by
  have d := run.prepare.decide.{u} ok src run.observed.measured
  rw [run.verdict]
  exact ⟨d.passed,d.rejected,fun _ _ => run.gate.trans (d.exact _ _).symm⟩

omit run in
theorem Frame.execute (start : Frame w x dirty) (ok : LinuxSeed.verify seed = true)
    (a : Prepared p snap dirty h) (fit : Fits snap)
    (calls : Services seed h io (regs w (stage w x p snap))) :
    ∃ s es tr y, Native seed w x dirty p snap h io s es tr y := by
  obtain ⟨s,es,tr,obs⟩ := calls.run a
  exact ⟨s,es,tr,obs.native ok start a fit⟩

end FormLang.Stage2.ProofGate.Port
