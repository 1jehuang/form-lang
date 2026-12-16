import FormLang.Stage2.ProofLaunchJobs
import FormLang.Stage2.ProofDriverTerm
import FormLang.Stage2.AffineParserGuestDriver

/-! Observe all and only the checks reached from the staged caller. The
independent audit is a *test*, not a premise that parsers are correct.
We also expose the remaining conditions for the actual unaudited driver
verdict to suffice. A recorded x86 arithmetic exception is distinguished
from a driver rejection and from a failed parser correspondence check. -/
namespace FormLang.Stage2.ProofGate
open Artifact (Bytes)
open ProofSource (Plan Decl)
open ProofJobs (Job)
open ProofDriver (RAM Ports verdict Called checked run authorize)
open HostFile (Request)

universe u
variable {seed bs : Bytes} {files : Files} {p : Plan} {dirty h : RAM} {io : Ports}
  {s : TermQuote.Snapshot} {r : Request}

def FirstFault (p : Plan) (h : RAM) (io : Ports) :=
  verdict h io = 0 ∧ ∃ front j back f,
    p.emit.jobs = front ++ j :: back ∧
    (∀ k ∈ front, ProofDriver.attempt h io k = none) ∧ ProofDriver.attempt h io j = some f ∧
    run h io = ⟨front ++ [j],ProofJobs.count front,some f⟩ ∧
    (∀ k ∈ back, k ∉ (run h io).seen ∧ ¬Called h io k) ∧
    let loc := ProofDriver.locate (h 12000 + (ProofDriver.wire front).length + 1) f.index j.names
    ∀ dst, SelfHost.At (ProofDriver.output h io dst) 12005 [0,f.error,f.kind,f.code,f.index,loc.1,loc.2]

structure Walk (p : Plan) (h : RAM) (io : Ports) : Prop where
  verdict : ProofDriver.verdict h io = 1
  status : ∀ dst, SelfHost.At (ProofDriver.output h io dst) 12005 [1,0,0,0,0,0,0]
  all : run h io = ⟨p.emit.jobs,p.n,none⟩
  coverage : ((run h io).seen.flatMap Job.names).Perm (p.source.decls.map Decl.name)
  once : ((run h io).seen.flatMap Job.names).Nodup
  called : ∀ j ∈ p.emit.jobs, Called h io j
  decl : ∀ d ∈ p.source.decls, ∃ j, Called h io j ∧ d.name ∈ j.names ∧ checked h io j 524287 = 1 ∧
    (j.kind = 3 → checked h io j 524286 = j.names.length)

structure Audited (files : Files) (p : Plan) (s : TermQuote.Snapshot) (h : RAM) (io : Ports) : Prop where
  traversal : FirstFault p h io ∨ Walk p h io
  binding : authorize h io p = true ↔ verdict h io = 1 ∧ replay true files s (evidence p h io) = true
  sound : authorize h io p = true → Claims.{u} true files p s (evidence p h io) ∧ CheckedHeap.{u} p s h io

theorem Prepared.audit (a : Prepared p s dirty h) (seedOK : LinuxSeed.verify seed = true)
    (src : From true files p) (calls : ProofDriver.CheckedCalls seed h io) :
    Audited.{u} files p s h io := by
  have returns := calls.returned seedOK
  refine ⟨?_,?_,fun yes => ?_⟩
  · rcases ProofDriver.dispatch seedOK a.big src a.input returns with
      ⟨no,front,j,back,f,atJob,prev,fail,stop⟩ | ⟨ok,all,names,once,called,_⟩
    · exact .inl ⟨no,front,j,back,f,atJob,prev,fail,stop,(a.input.no_suffix src atJob prev fail).2,
        fun _ => a.input.failure_status atJob prev fail⟩
    · exact .inr ⟨ok,fun _ => ProofDriver.success_status ok,all,names,once,called,
        (a.input.by_declaration src).mp ok⟩
  · rw [ProofDriver.authorize_iff seedOK a.big src a.input returns,a.same]; rfl
  · obtain ⟨claims,heap,_⟩ := a.sound.{u} seedOK src returns yes
    exact ⟨claims,heap⟩

/-- Without carry replay, the alternative to the same result is witnessed
by a *reached* term checker instruction and its actual prefix and suffix. -/
theorem Prepared.audit_or_wrapped {record} (a : Prepared p s dirty h)
    (seedOK : LinuxSeed.verify seed = true) (src : From true files p)
    (calls : ProofDriver.NativeCalls seed h io record) :
    Audited.{u} files p s h io ∨ ProofDriver.Carry seed h io record :=
  calls.checked_or_wrapped.imp_left (a.audit seedOK src)

def Denied (p : Plan) (h : RAM) (io : Ports) (r : Request) (bs : Bytes) :=
  FirstFault p h io ∨ (Walk p h io ∧ (ProofDriver.corresponds h io p = false ∨
    r.check bs = false ∨ HostFile.referenceOK r.ref bs = false))

theorem Audited.denied (a : Audited files p s h io) :
    approved p h io r bs = false ↔ Denied p h io r bs := by
  rcases a.traversal with bad | good
  · simp [Denied,bad,approved,ProofDriver.authorize,bad.1]
  · have no : ¬ FirstFault p h io := fun h => by have := h.1; rw [good.verdict] at this; contradiction
    simp [Denied,no,good,approved,ProofDriver.authorize,good.verdict]
    cases ProofDriver.corresponds h io p <;> cases r.check bs <;> simp

/-- Slot 14 no longer needs a parser result premise. Slot 10 and slot 12
still have independent, executable source tests here. -/
def Remaining (p : Plan) (h : RAM) (io : Ports) :=
  ProofLogic.preflight p.assigned (ProofDriver.frames h io 4) = true ∧
  ProofTerms.preflight (ProofDriver.large (h 12012)) (ProofDriver.snapshot h) (ProofTerms.lines p)
    (ProofDriver.frames h io 3).head? = true

theorem parser_cuts (verified : LinuxSeed.verify seed = true) (affine : ProofDriver.AffineCalls seed h io) :
    approved p h io r bs = true ↔ verdict h io = 1 ∧ Remaining p h io ∧
      r.check bs = true ∧ HostFile.referenceOK r.ref bs = true := by
  rw [approved_iff,ProofDriver.authorize,Bool.and_eq_true,beq_iff_eq,ProofDriver.corresponds_iff]
  constructor
  · rintro ⟨⟨ok,source⟩,policy⟩
    exact ⟨ok,⟨source.logic,source.terms⟩,policy⟩
  · rintro ⟨ok,⟨logic,term⟩,policy⟩
    exact ⟨⟨ok,AffineParserGuest.driver_corresponds affine verified ok logic term⟩,policy⟩

end FormLang.Stage2.ProofGate
