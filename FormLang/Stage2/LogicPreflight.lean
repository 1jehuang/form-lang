import FormLang.Stage2.LogicParserNativeDriver
import FormLang.Stage2.LogicPreflightBinding

/-!
# Recovering logical correspondence from the reached slot 12 executions

The caller supplies native call observations (including the ADD check),
verified bytes, source origin and staged input. A successful driver walk
reaches every generated job. No parser comparison or slot 13 execution
is requested here. In particular, this does not prove deduction success
or verify the host invocation and staging services.
-/
namespace FormLang.Stage2.ProofDriver
open ProofJobs (Job)

variable {bs : Artifact.Bytes} {h : RAM} {io : Ports} {big : Bool} {files : ProofGate.Files}
  {p : ProofSource.Plan}

/-- The logic field of `Corresponds`, without a parser correctness or
preflight premise. Repeated premises and frames retain their order. -/
theorem LogicCalls.preflight (calls : LogicCalls bs h io) (verified : LinuxSeed.verify bs = true)
    (src : ProofGate.From big files p) (input : Input h p.emit) (ok : verdict h io = 1) :
    ProofLogic.preflight p.assigned (frames h io 4) = true := by
  rw [(projections src input ok).2.1]
  have order := (projection src).2.1
  obtain ⟨_,plan⟩ := src
  apply ProofLogic.preflight_of_publications plan.scope plan.parsed.distinct
  intro a hit
  let j : Job := ⟨4,[a.name],a.proof.payload a.premises⟩
  have sel : j ∈ select 4 p.emit.jobs := by
    rw [order]
    exact List.mem_map.mpr ⟨a,hit,rfl⟩
  obtain ⟨seen,pre⟩ := (input.all (verdict_iff.mp ok)).2 j (selected.mp sel).1
  exact (calls.report verified seen rfl).frame rfl pre rfl

end FormLang.Stage2.ProofDriver
