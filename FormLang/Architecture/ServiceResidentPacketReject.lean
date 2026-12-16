import FormLang.Architecture.ServiceResidentPacketOrigin

namespace FormLang.Architecture.ServiceResidentWitnessElf.Packet
open Backend.X64
open Dispatch.Low (touch)
open Scrub.Low (byte)
open Admission (slotLayout outer inner start octet)
open Gate (S)

theorem rejected {ram f nonce n s t fs x e y k}
    (d : Controller.Delivery ram f nonce n s t fs x e y k) (bad : e.frame.decode = none) :
    Admission.choose x e.frame.owner = .reject ∧ e.response = .rejected ∧
    ServiceResidentCalls.work e = none ∧ t = s ∧ e.post = s e.frame.owner := by
  have choice : Admission.choose x e.frame.owner = .reject := by
    rw [Admission.choose, Admission.parsed (input d).1, bad]
    rfl
  obtain ⟨response, unchanged⟩ := d.post.ledger.malformed_unchanged bad
  refine ⟨choice, response, ?_, unchanged, d.balance.trans (congrFun unchanged _)⟩
  rw [← d.selected, choice]
  rfl

#print axioms rejected

end FormLang.Architecture.ServiceResidentWitnessElf.Packet
