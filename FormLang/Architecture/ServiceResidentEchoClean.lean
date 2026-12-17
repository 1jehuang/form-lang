import FormLang.Architecture.ServiceResidentEchoFrame

namespace FormLang.Architecture.ServiceResidentWitnessElf.Echo
open Backend.X64
open Dispatch.Low (touch)
open Packet (Code)
open Scrub.Low (byte)
open Sys.KResident (Entry)
open ServicePilotWirePoll (Status)
/-- Every successful ACK prefix preserves the guest certificates and sent bytes. -/
theorem Trail.clean {ram e fs bank v i r out st d n t}
    (p : Trail st d n (initial v i r out) t) (s : Controller.Sanitized ram e fs v)
    (a : Admission.Holds bank v) :
    Controller.Sanitized ram e fs (machine t) ∧ Admission.Holds bank (machine t) ∧
    t.sent = out := by
  obtain ⟨sent, _, mem, _⟩ := p.frame
  have keep (b : Nat) (h : b ≤ 0x113000 ∨ 0x11b800 ≤ b) :
      (machine t).m.mem b = v.m.mem b := mem b (by unfold Scratch; omega)
  refine ⟨⟨?_, s.fresh.transport (fun b hb => keep b (by omega)),
    s.pending.transport (fun b lo _ => keep b (by omega)), ?_⟩,
    a.transport (fun b lo _ => keep b (.inr lo)), sent⟩
  · intro b lo hi
    rw [← s.stage b lo hi, byte, byte, keep _ (by unfold cell; omega)]
  · intro j hj
    rw [← s.slot j hj, byte, byte, keep _ (by unfold cell Admission.start; omega)]

#print axioms Trail.clean

end FormLang.Architecture.ServiceResidentWitnessElf.Echo
