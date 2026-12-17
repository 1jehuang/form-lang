import FormLang.Architecture.ServiceResidentTransferReceipt
import FormLang.Architecture.ServiceResidentTransferReadback
import FormLang.Architecture.ServiceResidentTransferBank
import FormLang.Architecture.ServiceResidentTransferBoundary

namespace FormLang.Architecture.ServiceResidentWitnessElf.Transfer
open Backend.X64 Sys.KService
open ServiceResidentStage (Op Addr Trace Paid Handoff Ready Copied sites cost copyCost)
open Gate (S)
open Packet (data Code)
variable {ram dev x e z y w b j dst}

/-- The endpoint is unique in time. Every earlier cut resumes on the same
clock, including cuts before the frame was parsed or payment was known. -/
theorem Receipt.cuts (r : Receipt ram dev x e z y w b j dst) (k : Nat) :
    (drive k (Gate.entry z) ≠ none ↔ k ≤ elapsed x e) ∧
    ((∃ v, drive k (Gate.entry z) = some v ∧ exit v.pc) ↔ k = elapsed x e) ∧
    ∀ v, drive k (Gate.entry z) = some v → drive (elapsed x e-k) v = some dst :=
  first r.full r.terminal k

theorem Receipt.stage (r : Receipt ram dev x e z y w b j dst) {q k v}
    (ok : Issue.choice x e = .run q)
    (h : drive (Issue.elapsed x e + k) (Gate.entry z) = some v) :
    Cut e.frame.owner q w dst.cpu k v := by
  rw [issued r.admission r.selected ok] at h
  exact (r.invoke q ok).2.cut h

/-- Memory before the flag clear, after it but before the staging writes,
and finally after any part of the copy, spills and CALL. No success premise. -/
theorem Receipt.memory (r : Receipt ram dev x e z y w b j dst) {k v}
    (h : drive k (Gate.entry z) = some v) :
    (k < 17 → v.cpu.m.mem = z.m.mem) ∧
    (17 ≤ k → ∀ a, Issue.Away e.frame.owner a →
      (∀ q, Issue.choice x e = .run q → ¬ Write q a) → v.cpu.m.mem a = x.m.mem a) := by
  by_cases le : k ≤ Issue.elapsed x e
  · rw [prior r.admission r.selected k le] at h
    obtain ⟨pre,post⟩ := r.admission.prefix_memory r.selected h
    exact ⟨pre,fun later a away _ => post later a away⟩
  have limit := (r.cuts k).1.mp (by rw [h]; exact nofun)
  have hit : ∃ q, Issue.choice x e = .run q := by
    apply Classical.byContradiction
    intro no
    rw [(r.unpaid no).1] at limit
    exact le limit
  obtain ⟨q,ok⟩ := hit
  have minIssue := (Issue.duration r.admission).1
  have cut := r.stage (v := v) (k := k - Issue.elapsed x e) ok (by rw [Nat.add_sub_of_le (by omega)]; exact h)
  have same := (r.admission.prefix_memory r.selected (r.admission.run r.selected)).2 (by omega)
  exact ⟨by omega,fun _ a away other => (cut.memory _ (other q ok)).trans (same a away)⟩

#print axioms Receipt.cuts
#print axioms Receipt.stage
#print axioms Receipt.memory

end FormLang.Architecture.ServiceResidentWitnessElf.Transfer
