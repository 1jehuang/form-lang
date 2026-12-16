import FormLang.Architecture.ServiceResidentIssueService

namespace FormLang.Architecture.ServiceResidentWitnessElf.Issue
open Backend.X64
open Dispatch.Low (touch)
open Scrub.Low (byte)
open Admission (account bankLayout)
open Gate (S)
open Packet (data Code)
open ServiceResidentPacked (clear)

/-- Publish from the live post-service state without identifying its CPU or
step count with the delivery witness. -/
theorem publication {ram f nonce n s t fs x e v k b j}
    (d : Controller.Delivery ram f nonce n s t fs x e v k)
    (p : Admission.Post s t e.frame x b e.response j) :
    ServiceResidentPacked.Cleared b (clear b e.frame.owner) e.frame.owner ∧
    Publish.Post e t (clear b e.frame.owner) nonce := by
  have row := d.before.pending.rows e.frame (.head _)
  have c := ServiceResidentPacked.cleared b e.frame.owner row.owner
  refine ⟨c, Publish.post row.owner d.balance d.number d.limit (p.after.transport ?_) ?_ ?_⟩
  · intro a lo hi
    exact c.keep.frame _ (by omega)
  · exact (c.keep.frame _ (by decide)).trans ((p.ticket _ (by decide) (by decide)).trans d.before.seq)
  · exact (c.keep.frame _ (by decide)).trans ((p.ticket _ (by decide) (by decide)).trans d.before.boot)

#print axioms publication

end FormLang.Architecture.ServiceResidentWitnessElf.Issue
