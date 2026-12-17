import FormLang.Architecture.ServiceResidentRefusalView

namespace FormLang.Architecture.ServiceResidentWitnessElf.Refusal
open Backend.X64
open ServicePilotLiveDecode (bytes)
open ServicePilotWirePoll (Status)
open ServiceResidentWipe
open Sys.KResident (Entry)
open Packet (Code)
open Scrub.Low (byte)

/-- During wiping, `y.base` is the frozen input to scrub. These certificates
concern that input, not fully erased memory after the stores. -/
theorem Cut.clean {origin ram f nonce x e v bank fs ie st d i r out k left z y}
    (c : Cut origin v ie st d i r out k left z y) (s : Transmit.Source ram f nonce x e v bank fs) :
    Controller.Sanitized ram e fs y.base ∧ Admission.Holds bank y.base ∧
      ∃ m, m ≤ 35 ∧ y.sent = out ++ (e.bytes nonce).take m := by
  have keep (b : Nat) (h : b ≤ 0x113000 ∨ 0x11b800 ≤ b) :
      y.base.m.mem b = v.m.mem b := c.memory b (by unfold Echo.Scratch; omega)
  refine ⟨⟨?_, s.clean.fresh.transport (fun b hb => keep b (by omega)),
    s.clean.pending.transport (fun b lo _ => keep b (by omega)), ?_⟩,
    s.accounts.transport (fun b lo _ => keep b (.inr lo)), ?_⟩
  · intro b lo hi
    rw [← s.clean.stage b lo hi, byte, byte, keep _ (by unfold cell; omega)]
  · intro j hj
    rw [← s.clean.slot j hj, byte, byte, keep _ (by unfold cell Admission.start; omega)]
  · rw [← s.record]
    exact c.output

#print axioms Cut.clean

end FormLang.Architecture.ServiceResidentWitnessElf.Refusal
