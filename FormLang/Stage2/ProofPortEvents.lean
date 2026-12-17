import FormLang.Stage2.ProofPortNative

/-! Connect an individual source job to an actual dispatch site of the
fetched caller and to the invoked guest. The service transition starts
with the measured CALL and ends with the matching RET. Prefix and suffix
retain the ordered event history. -/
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

variable {e : Event} {c : Nat} {m g : RAM} {v : Invocation} {j : ProofJobs.Job}

/-- A reached event, with the physical contents visible on both sides of
the dispatcher. Neither projected RAM is restricted to a guessed extent. -/
def Issued (seed : Bytes) (w : Window) (entry y : State) (es : List Event)
    (cmd : Nat) (m g : RAM) (v : Invocation) :=
  ∃ ip pre e rest site caller a exit b post,
    address seed 21 = some (imageBase + ip) ∧ es = pre ++ e :: rest ∧
    Steps seed w (service seed) [] ip entry (site+31) caller pre ∧
    HostPort.Action seed w (service seed) pre e site caller a exit b post ∧
    Steps seed w (service seed) (pre ++ [e]) (site+40) post returnIP y rest ∧
    e.command = cmd ∧ (a.reg .rdx).toNat = cmd ∧
    Same (LinuxExec.view w.toWindow a).mem m ∧ Same (LinuxExec.view w.toWindow b).mem g ∧
    Same (LinuxExec.view w.toWindow a).mem (LinuxExec.view v.window v.initial).mem ∧
    Same (LinuxExec.view w.toWindow b).mem (LinuxExec.view v.window v.final).mem ∧
    Nested seed e v ∧ Clean seed cmd v

private theorem visible {a : State} (mapped : Mapped w a.mem m) (seen : HostedProof.Guest m g) :
    Same (LinuxExec.view w.toWindow a).mem g := by
  intro i hi
  rw [← HostPort.view_upper]
  exact (mapped _ (by unfold LinuxSeed.guestWords LinuxSeed.hostWords at *; omega)).trans (seen i hi)

variable (run : Native seed w x dirty p snap h io s es tr y)
include run

private theorem Native.at_call (hit : e ∈ es) (dispatch : HostedProof.Dispatch c m g e)
    (nested : Nested seed e v) (clean : Clean seed c v) :
    Issued seed w (stage w x p snap) y es c m g v := by
  obtain ⟨ip,addr,steps⟩ := run.trace
  obtain ⟨pre,rest,eq⟩ := List.append_of_mem hit
  rw [eq] at steps
  obtain ⟨site,caller,a,exit,b,post,start,call,tail⟩ := steps.at_event
  rw [List.nil_append] at call tail
  have returned : HostedProof.Guest e.after g := dispatch.after.symm ▸ HostedProof.guest_overlay _ g
  exact ⟨ip,pre,e,rest,site,caller,a,exit,b,post,addr,eq,start,call,tail,dispatch.command,
    call.request.rdx.trans dispatch.command,visible call.request.ram dispatch.input,
    visible call.effect.ram returned,visible call.request.ram nested.input,
    visible call.effect.ram nested.output,nested,clean⟩

theorem Native.parser (reached : j ∈ (ProofDriver.run h io).seen) :
    Issued seed w (stage w x p snap) y es (ProofDriver.parser j.kind)
      (ProofDriver.parserInput h j) (ProofDriver.parsed h io j) (tr.parse j) := by
  obtain ⟨_,hit,dispatch,nested,clean⟩ := run.observed.trace.parse j reached
  exact run.at_call hit dispatch nested clean

theorem Native.checker (reached : ProofDriver.Called h io j) :
    Issued seed w (stage w x p snap) y es (ProofDriver.parser j.kind + 1)
      (ProofDriver.restore h (ProofDriver.frame h io j)) (ProofDriver.checked h io j) (tr.check j) := by
  obtain ⟨_,hit,dispatch,nested,clean⟩ := run.observed.trace.check j reached
  exact run.at_call hit dispatch nested clean

theorem Native.coverage (ok : LinuxSeed.verify seed = true) (src : From true files p)
    (yes : flag w y = 1) (decl : ProofSource.Decl) (hit : decl ∈ p.source.decls) :
    ∃ j, decl.name ∈ j.names ∧ ProofDriver.checked h io j 524287 = 1 ∧
      Issued seed w (stage w x p snap) y es (ProofDriver.parser j.kind)
        (ProofDriver.parserInput h j) (ProofDriver.parsed h io j) (tr.parse j) ∧
      Issued seed w (stage w x p snap) y es (ProofDriver.parser j.kind + 1)
        (ProofDriver.restore h (ProofDriver.frame h io j)) (ProofDriver.checked h io j) (tr.check j) := by
  have walk := ((Native.decision.{0} run ok src).1.mp yes).1
  obtain ⟨j,called,mem,passed,_⟩ := walk.decl decl hit
  exact ⟨j,mem,passed,run.parser called.1,run.checker called⟩

end FormLang.Stage2.ProofGate.Port
