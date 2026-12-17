import FormLang.Architecture.ServiceResidentTransferDefs
import FormLang.Architecture.ServiceResidentIssue
import FormLang.Architecture.ServiceResidentPacketKeep

namespace FormLang.Architecture.ServiceResidentWitnessElf.Transfer
open Backend.X64 Sys.KService
open ServiceResidentStage (Op Addr Trace Paid Handoff Ready Copied sites cost copyCost)
open Gate (S)
open Packet (data Code)

/-- Live staging inputs at the successful issue edge in the fixed 64-bit projection. -/
theorem source {ram f nonce n s t fs x e y w b j q}
    (d : Issue.Settled ram f nonce n s t fs x e y w b j)
    (r : Issue.choice x e = .run q) :
    Code w.m.mem ∧ w.r RSP = 0x11af90 ∧ Paid e.frame.owner q w := by
  obtain ⟨_, _, delivery⟩ := d.projected
  refine ⟨d.origin.code.keep ?_, d.issue.regs.1.trans delivery.before.sp, d.entered.2.2.2 q r⟩
  intro a lo hi
  exact (d.issue.mirror a (by omega) (by omega)).trans
    (Admission.frame x d.issue.parsed.row.owner a (by omega))

#print axioms source
end FormLang.Architecture.ServiceResidentWitnessElf.Transfer
