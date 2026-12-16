import FormLang.Architecture.ServiceResidentPacketDefs

namespace FormLang.Architecture.ServiceResidentWitnessElf.Packet
open Backend.X64
open Dispatch.Low (touch)
open Scrub.Low (byte)
open Admission (slotLayout outer inner start octet)
open Gate (S)

theorem input {ram f nonce n s t fs x e y k}
    (d : Controller.Delivery ram f nonce n s t fs x e y k) :
    Admission.Row x e.frame ∧ x.r 5 = e.frame.owner ∧ x.m.mem 0x11b400 = n ∧ n < 2^64-1 := by
  refine ⟨d.before.pending.rows e.frame (.head _), d.index, d.before.seq, ?_⟩
  have lim := d.limit
  rw [d.number] at lim
  omega

theorem row_count {x f} (a : Admission.Row x f) :
    tag x f.owner = 1 ∧ count x f.owner = f.packet.length ∧ count x f.owner ≤ 268 := by
  have len : count x f.owner = f.packet.length := by
    simp only [count, outer, slotLayout]
    rw [show 0x11c101+271*f.owner = start f.owner+1 by unfold Admission.start; omega,
        show 0x11c102+271*f.owner = start f.owner+2 by unfold Admission.start; omega]
    exact a.count
  exact ⟨a.tag, len, by rw [len]; exact a.size⟩

#print axioms input
#print axioms row_count

end FormLang.Architecture.ServiceResidentWitnessElf.Packet
