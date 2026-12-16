import FormLang.Architecture.ServiceResidentIssueProjection
import FormLang.Architecture.ServiceResidentIssueRegisters

namespace FormLang.Architecture.ServiceResidentWitnessElf.Issue
open Backend.X64
open Dispatch.Low (touch)
open Scrub.Low (byte)
open Admission (account bankLayout)
open Gate (S)
open Packet (data Code)
open ServiceResidentStage

private theorem issueStack (x : XSt) (i : Nat) : (Admission.issue x i).r RSP = x.r RSP := by
  rw [Admission.issue]
  cases Admission.choose x i <;> rfl

/-- Transfer the bank and staging inputs to the account-store CPU in the fixed
64-bit resident projection. This does not establish hardware or C reachability. -/
theorem handoff {ram f nonce n s t fs x e y k z w}
    (d : Controller.Delivery ram f nonce n s t fs x e y k)
    (o : Packet.Origin ram f nonce x e) (r : Packet.Checked x z e)
    (m : Mirrors (Admission.issue x e.frame.owner) w) (sp : w.r RSP = z.r RSP)
    (args : ∀ q, Admission.choose x e.frame.owner = .run q →
      w.r 1 = data e.frame.owner ∧ w.r 10 = z.r 10 ∧ w.r 11 = z.r 11) :
    Admission.Holds t w ∧ Ready w ∧
    (∀ q, Admission.choose x e.frame.owner = .run q → Paid e.frame.owner q w) := by
  have stack := (r.result.path.frame.live d.before).sp.trans d.before.sp.symm
  refine ⟨held m d.post.paidBefore, prepared m (sp.trans (stack.trans (issueStack _ _).symm))
    (Admission.ready d.before.ready r.row.owner), ?_⟩
  intro q run
  have ok : e.frame.decode = some q := by
    rw [Admission.choose, Admission.parsed r.row] at run
    unfold Admission.decideRow at run
    iterate 4 split at run <;> try contradiction
    cases run
    assumption
  obtain ⟨_, _, _, _, _, _, _, test, len, _⟩ := regs o r ok
  obtain ⟨cx, u, v⟩ := args q run
  have h := (Admission.paid r.row run).1
  exact staging m (cx.trans h.packet.symm) (u.trans (test.trans h.test.symm))
    (v.trans (len.trans h.len.symm)) h

#print axioms handoff

end FormLang.Architecture.ServiceResidentWitnessElf.Issue
