import FormLang.Stage2.ProofDriverNative

/-! The ordinary driver status suffices for *all* source checks under
observed guest invocations with successful arithmetic replay. In particular,
the driver need not run the independent verifier, compare transcripts or
ask whether some other proof could have succeeded. This is a statement
about the caller algorithm, separate from the slot 21 control proof. -/
namespace FormLang.Stage2.ProofGate
open Artifact (Bytes)
open ProofSource (Plan)
open ProofDriver (Trace Invoked Monitored RAM Ports verdict authorize)
open HostFile (Request)

universe u
variable {seed bs : Bytes} {files : Files} {p : Plan} {dirty h : RAM} {io : Ports}
  {s : TermQuote.Snapshot} {t : Trace} {r : Request}

/-- No replay of the source or inspection of a parser's internals. -/
def permit (h : RAM) (io : Ports) (r : Request) (bs : Bytes) :=
  verdict h io == 1 && r.check bs && HostFile.referenceOK r.ref bs

theorem permit_iff : permit h io r bs = true ↔
    verdict h io = 1 ∧ r.check bs = true ∧ HostFile.referenceOK r.ref bs = true := by
  simp only [permit,Bool.and_eq_true,beq_iff_eq,and_assoc]

/-- The positive branch carries exact coverage, proof meaning and rooted
ordered table contents. The negative branch pins the actual first fault.
There is no third outcome for a parser mismatch after a positive verdict. -/
structure Decision (files : Files) (p : Plan) (s : TermQuote.Snapshot) (h : RAM) (io : Ports) : Prop where
  audit : Audited.{u} files p s h io
  passed : verdict h io = 1 ↔ Walk p h io ∧ Claims.{u} true files p s (evidence p h io) ∧
    CheckedHeap.{u} p s h io
  rejected : verdict h io = 0 ↔ FirstFault p h io
  exact : ∀ r bs, approved p h io r bs = permit h io r bs

theorem Prepared.decide (a : Prepared p s dirty h) (verified : LinuxSeed.verify seed = true)
    (src : From true files p) (calls : Monitored seed h io t) : Decision.{u} files p s h io := by
  have audit := a.audit.{u} verified src calls.checkers
  have yes := calls.authorized verified src a.input
  refine ⟨audit,⟨fun ok => ?_,fun good => good.1.verdict⟩,⟨fun no => ?_,fun bad => bad.1⟩,?_⟩
  · rcases audit.traversal with stop|walk
    · cases stop.1.symm.trans ok
    · exact ⟨walk,audit.sound (yes.mpr ok)⟩
  · rcases audit.traversal with stop|walk
    · exact stop
    · cases walk.verdict.symm.trans no
  · intro r file
    apply Bool.eq_iff_iff.mpr
    rw [approved_iff,permit_iff,yes]

theorem Prepared.decide_or_carry (a : Prepared p s dirty h) (verified : LinuxSeed.verify seed = true)
    (src : From true files p) (calls : Invoked seed h io t) :
    Decision.{u} files p s h io ∨ t.overflow seed h io := by
  cases e : t.clean seed h io with
  | true => exact .inl (a.decide verified src ⟨calls,e⟩)
  | false => exact .inr ((calls.failure verified).mp e)

theorem Decision.failed (d : Decision files p s h io) : permit h io r bs = false ↔
    FirstFault p h io ∨ Walk p h io ∧ (r.check bs = false ∨ HostFile.referenceOK r.ref bs = false) := by
  rcases d.audit.traversal with bad|good
  · simp [permit,bad.1,bad]
  have no : ¬FirstFault p h io := fun f => by cases f.1.symm.trans good.verdict
  cases policy : r.check bs <;> simp [permit,no,good.verdict,good,policy]

theorem Decision.replay (d : Decision files p s h io) (pass : verdict h io = 1) :
    ProofGate.replay true files s (evidence p h io) = true := by
  have claims := (d.passed.mp pass).2.1
  exact replay_iff.mpr ⟨p,claims.source,claims.checked⟩

end FormLang.Stage2.ProofGate
