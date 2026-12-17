import FormLang.Architecture.ServiceResidentTransferCut
import FormLang.Architecture.ServiceResidentTransferReads

namespace FormLang.Architecture.ServiceResidentWitnessElf.Transfer
open Backend.X64 Sys.KService
open ServiceResidentStage (Op Addr Trace Paid Handoff Ready Copied sites cost copyCost)
open Gate (S)
open Packet (data Code)

/-- A fetched MOVZX resolves to the selected packet even without a strict cut bound. -/
theorem Cut.load {i q w c k v} (r : Cut i q w c k v) {rd addr fall}
    (f : fetch v.cpu.m.mem v.pc = some (.movzx rd addr,fall)) :
    Value i q v.cpu (addr.eval v.cpu) ∧
      (∀ j, i ≠ j → addr.eval v.cpu < data j ∨ data j + 268 ≤ addr.eval v.cpu) := by
  apply reads r.before r.paid
  refine Allowed.read ?_ f
  rcases v with ⟨pc,x⟩
  have a := r.after
  generalize ServiceResidentStage.cost q.code.length - k = n at a
  cases a with
  | done => simp [fetch] at f
  | step h _ permit _ => exact ⟨_, _, (fetch_eq r.code _).trans h, permit⟩

#print axioms Cut.load

end FormLang.Architecture.ServiceResidentWitnessElf.Transfer
