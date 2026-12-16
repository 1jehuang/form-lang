import FormLang.Architecture.ServiceResidentIssueWords

namespace FormLang.Architecture.ServiceResidentWitnessElf.Issue
open Backend.X64
open Dispatch.Low (touch)
open Scrub.Low (byte)
open Admission (account bankLayout)
open Gate (S)
open Packet (data Code)

/-- Live inputs to the epoch reader in the fixed resident projection. -/
theorem regs {ram f nonce x e y q} (o : Packet.Origin ram f nonce x e)
    (r : Packet.Checked x y e) (ok : e.frame.decode = some q) :
    y.r RSP = 0x11af90 ∧ y.r 9 = 0 ∧ y.r 1 = data e.frame.owner ∧
    y.r 2 = e.frame.owner ∧ y.r 5 = e.frame.owner ∧ y.r 6 = 1 ∧
    y.r 8 = (if q.cancel then 1 else 0) ∧ y.r 10 = q.code.length ∧
    y.r 11 = q.code.length ∧ q.epoch = Admission.little 8 y (data e.frame.owner) 8 := by
  obtain ⟨z,hit⟩ := o.hit
  obtain ⟨_,_,_,_,_,_,d⟩ := o.served
  have fr : Packet.Frame x y := r.result.path.frame
  have zero : x.r 9 = 0 := by
    rw [hit.post]
    exact (Gate.effect hit.valid).2.2.2.2.1
  obtain ⟨l,_,epoch,_,_,cancel,len⟩ := r.loaded ok
  refine ⟨(fr.live d.before).sp, ?_, l.pointer, l.owner, fr.index.trans r.index, l.tag,
    ?_, l.saved.trans (l.length.symm.trans len.symm), len.symm, ?_⟩
  · exact (fr.regs 9 (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)).trans zero
  · have valid := (Packet.wire r.row).mp (by rw [ok]; nofun)
    have bound : y.r 8 ≤ 1 := by rw [l.flag]; exact valid.2.2.2
    rw [cancel]
    simp only [beq_iff_eq]
    split <;> omega
  · rwa [l.pointer] at epoch

#print axioms regs

end FormLang.Architecture.ServiceResidentWitnessElf.Issue
