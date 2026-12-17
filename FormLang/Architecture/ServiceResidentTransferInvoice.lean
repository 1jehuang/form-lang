import FormLang.Architecture.ServiceResidentTransferCharge
import FormLang.Architecture.ServiceResidentIssue

namespace FormLang.Architecture.ServiceResidentWitnessElf.Transfer
open Backend.X64 Sys.KService
open ServiceResidentStage (Op Addr Trace Paid Handoff Ready Copied sites cost copyCost)
open Gate (S)
open Packet (data Code)

/-- Guest and reset charges remaining after the transfer to callee entry. -/
def remainder (e : Sys.KResident.Entry) : Nat :=
  ((ServiceResidentCalls.work e).toList.map (fun q => 25 + Guest.meter q.input.toNat q.code + 4126)).sum

/-- In the fixed 64-bit resident projection, transfer already pays for staging. -/
theorem invoice {ram f nonce n s t fs x e y w b j}
    (d : Issue.Settled ram f nonce n s t fs x e y w b j) :
    elapsed x e + remainder e = Issue.elapsed x e + j ∧
    j = extra (Issue.choice x e) + remainder e := by
  obtain ⟨_, _, delivery⟩ := d.projected
  have selected : (Issue.choice x e).job = ServiceResidentCalls.work e := delivery.selected
  have split : j = extra (Issue.choice x e) + remainder e := by
    rw [d.billed, ServiceResident.billed, remainder, ← selected]
    cases Issue.choice x e with
    | reject | cancel => rfl
    | run q => simp [Admission.Decision.job, extra, ServiceResident.price, Nat.add_assoc]
  exact ⟨by rw [elapsed, Nat.add_assoc, ← split], split⟩

#print axioms invoice

end FormLang.Architecture.ServiceResidentWitnessElf.Transfer
