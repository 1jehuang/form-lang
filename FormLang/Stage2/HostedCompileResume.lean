import FormLang.Stage2.HostedCompileBudget

/-!
# Re-measuring exactly the pending compiler request

Fix the candidate, snapshot, events and compiler state before changing
the proof bound. This is a theorem about witnesses, not an executable
resume mechanism or an assertion that some finite bound will work.
-/
namespace FormLang.Stage2.HostedCompile
open Artifact (Bytes)
open ProofGate (Files From Prepared)
open ProofSource (Plan)
open ProofInbox (Root Directory)
open ProofInbox.Metadata (Inputs)
open ProofDriver.Budget (ports audit peak incomplete_iff audit_exact)

variable {seed file : Bytes} {fuel other : Nat} {e : Inputs} {world : Directory}
  {ev : Event} {es : List Event} {files : Files} {p : Plan} {s z : St} {q : Root}
  {snap : TermQuote.Snapshot}

namespace PendingAudit
variable (h : PendingAudit seed fuel e world q files p s z es)
include h

theorem prepared : ∃ snap, From true files p ∧ Prepared p snap (sent z) (sent z) := by
  obtain ⟨_,_,_,_,_,front,gap,_⟩ := h.chain
  obtain ⟨u,built,_,copy⟩ := gap.chain
  exact ⟨packet p u,front.source,
    copy.request.prepared copy.valid built.product.input.bound front.source built.product.pending⟩

theorem no_proof : ∀ ev ∈ es, ev.command ≠ 21 := by
  obtain ⟨_,_,_,_,_,front,gap,rfl⟩ := h.chain
  obtain ⟨_,built,_⟩ := gap.chain
  exact List.forall_mem_append.mpr ⟨front.calls.not_proof,built.not_proof⟩

theorem pending_iff (ok : LinuxSeed.verify seed = true) :
    PendingAudit seed other e world q files p s z es ↔ audit seed other (sent z) = false := by
  refine ⟨fun next => (incomplete_iff ok).mp next.cut.2.2,?_⟩
  intro bad
  obtain ⟨_,_,_,_,_,front,gap,eq⟩ := h.chain
  exact ⟨_,_,_,_,_,front,⟨gap.chain,(incomplete_iff ok).mpr bad⟩,eq⟩

/-- When a remeasurement works, the final event is an actual slot 21
transaction on the memory in the original caller, not a second candidate. -/
theorem choose (ok : LinuxSeed.verify seed = true) (fit : HostPort.Fits s) :
    ∃ snap file, Prepared p snap (sent z) (sent z) ∧
      ∀ n, audit seed n (sent z) = true ↔
        ∃ out, ∃ ev : Event, ev.before = sent z ∧
          Transaction seed n e world q files p s out es ev snap file := by
  obtain ⟨u,first,last,snap,file,front,gap,eq⟩ := h.chain
  obtain ⟨v,built,path,copy⟩ := gap.chain
  have product := built.product
  refine ⟨snap,file,?_,?_⟩
  · rw [←product.snapshot]
    exact copy.request.prepared copy.valid product.input.bound front.source product.pending
  intro n
  constructor
  · intro tests
    obtain ⟨out,ev,memory,judged⟩ := judge_at ok front.source product.input product.pending
      (built.fits (front.fits fit)) path copy tests
    exact ⟨out,ev,memory,_,first,last,front,⟨v,built,judged⟩,eq⟩
  · rintro ⟨_,_,memory,transaction⟩
    rw [← memory]; exact transaction.measured.1

theorem resume (ok : LinuxSeed.verify seed = true) (fit : HostPort.Fits s)
    (yes : audit seed other (sent z) = true) :
    ∃ out, ∃ ev : Event, ∃ snap file, ev.before = sent z ∧
      Transaction seed other e world q files p s out es ev snap file ∧ fuel < peak seed other ev.before := by
  obtain ⟨snap,file,_,any⟩ := h.choose ok fit
  obtain ⟨out,ev,mem,tx⟩ := (any other).mp yes
  refine ⟨out,ev,snap,file,mem,tx,?_⟩
  apply (ProofDriver.Budget.incomplete_exact ok tx.measured.2 tx.measured.1).mp
  rw [mem]; exact h.cut.2.2

end PendingAudit

end FormLang.Stage2.HostedCompile
