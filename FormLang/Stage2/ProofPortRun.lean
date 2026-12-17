import FormLang.Stage2.HostedProof
import FormLang.Stage2.ProofPortContract
import FormLang.Stage2.LinuxExecStage

/-! Reach the real slot-21 status packet. The caller sees only the flag,
claim policy and reference comparison. No source-replay test is inserted
here. On a rejected job even the error code and location are those of the
first failure in the source-ordered walk, not a reconstructed diagnostic
for some other rejected job. -/
namespace FormLang.Stage2.ProofGate.Port
open ProofDriver (RAM Ports Trace Monitored verdict Invocation)
open HostedProof (St Event Executed Recorded Projection Clean Run)
open Artifact (Bytes)
open TermQuote (Snapshot)
open ProofSource (Plan)

universe u
abbrev Registers := Fin 22 → Nat
variable {seed file : Bytes} {files : Files} {h dirty : RAM} {io : Ports}
  {p : Plan} {snap : Snapshot} {es : List Event} {regs : Registers} {s : St}
  {tr : Trace} {r : HostFile.Request}

structure Visit (h : RAM) (io : Ports) (regs : Registers) (s : St) (es : List Event) : Prop where
  path : Run HostedProof.B.entry ⟨regs,h⟩ HostedProof.B.halt s es
  done : Executed h io s es

/-- The service hypothesis is scoped to reached events. Neither success
nor even a syntactically well-formed reply is among its fields. -/
def Services (seed : Bytes) (h : RAM) (io : Ports) (regs : Registers) :=
  ∀ ⦃s es⦄, Visit h io regs s es → Recorded seed es

/-- The only proof verdict a publication client needs to inspect. -/
def release (s : St) (r : HostFile.Request) (file : Bytes) :=
  s.mem 12005 == 1 && r.check file && HostFile.referenceOK r.ref file

theorem visit (a : Prepared p snap dirty h) (io : Ports) (regs : Registers) :
    ∃ s es, Visit h io regs s es := by
  obtain ⟨s,es,path,done⟩ := HostedProof.execute a.setup a.input io regs
  exact ⟨s,es,path,done⟩

theorem Visit.gate (v : Visit h io regs s es) : release s r file = permit h io r file := by
  rw [release,v.done.verdict_eq,permit]

structure Observed (seed : Bytes) (h : RAM) (io : Ports) (regs : Registers) (s : St)
    (es : List Event) (tr : Trace) : Prop extends Visit h io regs s es where
  responses : Recorded seed es
  issued : HostPort.Contract (HostedProof.ports seed (Clean seed)) es
  trace : Projection seed h io es tr (Clean seed)
  measured : Monitored seed h io tr

/-- Used only to extend the partial record to indices the audit never reads. -/
private def fallback : Invocation :=
  let x := LinuxExec.Staging.initial (fun _ => 0)
  ⟨LinuxExec.Staging.window,x,0,0,x⟩

theorem Visit.observe (v : Visit h io regs s es) (calls : Recorded seed es) :
    ∃ tr, Observed seed h io regs s es tr := by
  obtain ⟨tr,projection,mon⟩ := v.done.monitored fallback calls
  exact ⟨tr,v,calls,v.done.ordered.contract calls,projection,mon⟩

theorem Services.run (calls : Services seed h io regs) (a : Prepared p snap dirty h) :
    ∃ s es tr, Observed seed h io regs s es tr := by
  obtain ⟨s,es,v⟩ := visit a io regs
  exact ⟨s,es,v.observe (calls v)⟩

/-- With raw returns, arithmetic failure is localized to an actual nested
invocation. This branch makes no claim about correctness of the decision. -/
theorem Visit.project (v : Visit h io regs s es) (ok : LinuxSeed.verify seed = true)
    (calls : HostedProof.ReturnedCalls seed es) :
    ∃ tr, Projection seed h io es tr (fun _ _ => True) ∧
      (Monitored seed h io tr ∨ tr.overflow seed h io) := by
  obtain ⟨t,pr⟩ := v.done.project fallback calls
  refine ⟨t,pr,?_⟩
  cases eq : t.clean seed h io with
  | false => exact .inr ((pr.invoked.failure ok).mp eq)
  | true => exact .inl ⟨pr.invoked,eq⟩


/-- The successful branch identifies the *actual* checked stream and
receipt. The unsuccessful branch pins all seven diagnostic words and
rules out later calls. No implication from independent replay to a
successful driver bit is used. -/
structure Verdict (files : Files) (p : Plan) (snap : Snapshot) (h : RAM) (io : Ports) (s : St) : Prop where
  flag : s.mem 12005 = verdict h io
  accepted : s.mem 12005 = 1 ↔ Walk p h io ∧ Claims.{u} true files p snap (evidence p h io) ∧
    CheckedHeap.{u} p snap h io
  rejected : s.mem 12005 = 0 ↔ FirstFault p h io
  words : ∀ dst, ProofDriver.read s.mem 12005 7 =
    ProofDriver.read (ProofDriver.output h io dst) 12005 7
  policy : ∀ r file, release s r file = approved p h io r file
  denied : ∀ r file, release s r file = false ↔ FirstFault p h io ∨ Walk p h io ∧
    (r.check file = false ∨ HostFile.referenceOK r.ref file = false)

theorem Observed.verdict (run : Observed seed h io regs s es tr)
    (ok : LinuxSeed.verify seed = true) (src : From true files p) (a : Prepared p snap dirty h) :
    Verdict.{u} files p snap h io s := by
  have d := a.decide.{u} ok src run.measured
  exact ⟨run.done.verdict_eq,run.done.verdict_eq.symm ▸ d.passed,
    run.done.verdict_eq.symm ▸ d.rejected,fun _ => run.done.status_eq.trans ProofDriver.output_read.symm,
    fun _ _ => run.toVisit.gate.trans (d.exact _ _).symm,
    fun _ _ => by rw [run.toVisit.gate,d.failed]⟩

theorem Verdict.diagnostic (v : Verdict.{u} files p snap h io s) (no : s.mem 12005 = 0) :
    ∃ front j back f, p.emit.jobs = front ++ j :: back ∧
      (∀ k ∈ front, ProofDriver.attempt h io k = none) ∧ ProofDriver.attempt h io j = some f ∧
      (∀ k ∈ back, k ∉ (ProofDriver.run h io).seen ∧ ¬ProofDriver.Called h io k) ∧
      let loc := ProofDriver.locate (h 12000 + (ProofDriver.wire front).length + 1) f.index j.names
      ProofDriver.read s.mem 12005 7 = [0,f.error,f.kind,f.code,f.index,loc.1,loc.2] := by
  obtain ⟨_,front,j,back,f,eq,before,bad,_,after,words⟩ := v.rejected.mp no
  exact ⟨front,j,back,f,eq,before,bad,after,(v.words h).trans (ProofDriver.read_eq (words h))⟩

theorem Services.decide (calls : Services seed h io regs) (ok : LinuxSeed.verify seed = true)
    (src : From true files p) (a : Prepared p snap dirty h) :
    ∃ s es tr, Observed seed h io regs s es tr ∧ Verdict.{u} files p snap h io s := by
  obtain ⟨s,es,tr,obs⟩ := calls.run a
  exact ⟨s,es,tr,obs,obs.verdict ok src a⟩

end FormLang.Stage2.ProofGate.Port
