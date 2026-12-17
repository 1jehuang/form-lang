import FormLang.Architecture.ServiceResidentTransferCut
import FormLang.Architecture.ServiceResidentIssueDebit

namespace FormLang.Architecture.ServiceResidentWitnessElf.Transfer
open Backend.X64 Sys.KService
open ServiceResidentStage (Op Addr Trace Paid Handoff Ready Copied sites cost copyCost)
open Gate (S)
open Packet (data Code)

/-- Every staging cut in the fixed resident projection retains the issued debit. -/
theorem Cut.bank {x} {e : Sys.KResident.Entry} {y w z q c k v}
    (r : Cut e.frame.owner q w c k v) (a : Issue.Execution x e y w)
    (g : Gate.Accepted z x e.frame.owner) (ok : Issue.choice x e = .run q) :
    Admission.account Admission.bankLayout v.cpu e.frame.owner =
      ⟨(Issue.current x e).epoch+1,(Issue.current x e).fuel-q.code.length⟩ ∧
    ∀ i, i < 16 → i ≠ e.frame.owner → Admission.account Admission.bankLayout v.cpu i =
      Admission.account Admission.bankLayout x i := by
  have keep (i : Nat) (hi : i < 16) : Admission.account Admission.bankLayout v.cpu i =
      Admission.account Admission.bankLayout w i := by
    simp only [Admission.account, Admission.bankLayout, show 2^4 = 16 by rfl]
    rw [r.memory (0x11b800+16*i), r.memory (0x11b808+16*i)] <;>
      intro h <;> have := (store h).2.2.2 <;> omega
  obtain ⟨_,_,_,_,owner,others⟩ := a.store g ok
  exact ⟨(keep _ r.paid.slot).trans owner, fun i hi ne => (keep i hi).trans (others i ne).2⟩

#print axioms Cut.bank

end FormLang.Architecture.ServiceResidentWitnessElf.Transfer
